// cpp2lean's front end: walks Clang's AST of the functions written in the kept files and writes a
// resolved intermediate form as JSON. Everything a translator would otherwise have to guess is
// decided here, by Clang: which function a call resolves to (mangled name), whether it has a body in
// the kept files (translated) or not (external), every implicit conversion, every field's byte
// offset, every type's size, every temporary that needs destroying, the destructors of members.
#include "clang/AST/ASTConsumer.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/Mangle.h"
#include "clang/AST/RecordLayout.h"
#include "clang/AST/StmtCXX.h"
#include "clang/AST/CXXInheritance.h"
#include "llvm/Support/FormatVariadic.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Frontend/FrontendAction.h"
#include "clang/Tooling/CompilationDatabase.h"
#include "clang/Tooling/Tooling.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/raw_ostream.h"
#include <deque>
#include <map>
#include <set>
#include <string>
#include <vector>

using namespace clang;
namespace json = llvm::json;

static std::vector<std::string> Keep;
// Headers whose functions are translated when the kept code reaches them (not otherwise).
static std::vector<std::string> Follow;

namespace {

// An integer constant as JSON: a number when it fits in int64, else its decimal digits.
static json::Value num(const llvm::APSInt &V) {
  if (V.isSigned() ? V.getSignificantBits() <= 64 : V.getActiveBits() <= 63)
    return (int64_t)(V.isSigned() ? V.getSExtValue() : (int64_t)V.getZExtValue());
  llvm::SmallString<40> S;
  V.toString(S, 10);
  return std::string(S.str());
}
static json::Value num(const llvm::APInt &V, bool Signed) { return num(llvm::APSInt(V, !Signed)); }

struct IR {
  ASTContext &Ctx;
  SourceManager &SM;
  std::unique_ptr<MangleContext> MC;
  json::Object Types;                       // type id -> descriptor
  std::map<std::string, std::string> TyIds; // canonical type string -> id
  json::Object Records;                     // record qname -> layout
  std::set<const RecordDecl *> RecordsDone;
  std::deque<const FunctionDecl *> Work;
  std::set<const FunctionDecl *> Queued;
  json::Array Functions;
  json::Array Globals;
  std::set<const VarDecl *> GlobalsDone;
  std::map<const ValueDecl *, std::string> LocalNames;
  unsigned Fresh = 0;
  // Inside a lambda's call operator: the closure's field for each captured variable, and for `this`.
  llvm::DenseMap<const ValueDecl *, FieldDecl *> Caps;
  FieldDecl *ThisCap = nullptr;
  const CXXRecordDecl *Lambda = nullptr;

  json::Value captureField(const FieldDecl *FD, QualType T, StringRef Name) {
    json::Object Base;
    Base["e"] = "this";
    Base["cat"] = "pr";
    Base["ty"] = ty(Ctx.getPointerType(Ctx.getCanonicalTagType(Lambda)));
    json::Object O;
    O["e"] = "field";
    O["cat"] = "l";
    O["ty"] = ty(T);
    O["base"] = std::move(Base);
    O["arrow"] = true;
    O["name"] = Name.str();
    O["rec"] = qname(Lambda);
    O["off"] = (int64_t)(Ctx.getASTRecordLayout(Lambda).getFieldOffset(FD->getFieldIndex()) / 8);
    O["ref"] = FD->getType()->isReferenceType();
    return O;
  }

  IR(ASTContext &C) : Ctx(C), SM(C.getSourceManager()), MC(C.createMangleContext()) {}

  bool keptLoc(SourceLocation L) {
    if (L.isInvalid()) return false;
    L = SM.getExpansionLoc(L);
    auto F = SM.getFilename(L);
    for (auto &K : Keep)
      if (F.contains(K)) return true;
    return false;
  }
  bool followLoc(SourceLocation L) {
    if (L.isInvalid()) return false;
    L = SM.getExpansionLoc(L);
    auto F = SM.getFilename(L);
    for (auto &K : Follow)
      if (!K.empty() && F.contains(K)) return true;
    return false;
  }
  std::string fileOf(SourceLocation L) {
    L = SM.getExpansionLoc(L);
    auto F = SM.getFilename(L);
    auto P = F.find("clang/");
    return (P == StringRef::npos ? F : F.substr(P)).str();
  }
  unsigned lineOf(SourceLocation L) { return SM.getExpansionLineNumber(L); }

  // ---------------------------------------------------------------- names
  std::string mangle(GlobalDecl GD) {
    std::string S;
    llvm::raw_string_ostream OS(S);
    const auto *ND = cast<NamedDecl>(GD.getDecl());
    if (MC->shouldMangleDeclName(ND)) MC->mangleName(GD, OS);
    else OS << ND->getName();
    return OS.str();
  }
  GlobalDecl gd(const FunctionDecl *F) {
    if (auto *C = dyn_cast<CXXConstructorDecl>(F)) return GlobalDecl(C, Ctor_Complete);
    if (auto *D = dyn_cast<CXXDestructorDecl>(F)) return GlobalDecl(D, Dtor_Complete);
    return GlobalDecl(F);
  }
  std::string fname(const FunctionDecl *F) { return mangle(gd(F)); }
  std::string qname(const NamedDecl *D) {
    std::string S;
    llvm::raw_string_ostream OS(S);
    D->printQualifiedName(OS);
    return OS.str();
  }

  // A function is translated when its definition is written in a kept file (a template
  // instantiation counts when its pattern is).
  const FunctionDecl *keptDef(const FunctionDecl *F) {
    if (!F) return nullptr;
    const FunctionDecl *Def = nullptr;
    if (!F->isDefined(Def)) return nullptr;
    if (!Def->hasBody()) return nullptr;
    if (Def->isDependentContext() || Def->isTemplated()) return nullptr;
    const FunctionDecl *Pat = Def->getTemplateInstantiationPattern();
    SourceLocation L = (Pat ? Pat : Def)->getLocation();
    if (Def->isImplicit()) {
      // implicit special members of kept classes
      if (auto *M = dyn_cast<CXXMethodDecl>(Def))
        L = M->getParent()->getLocation();
    }
    if (!keptLoc(L) && !followLoc(L)) return nullptr;
    return Def;
  }
  json::Value callee(const FunctionDecl *F) {
    json::Object O;
    O["name"] = fname(F);
    O["q"] = qname(F);
    if (auto *Def = keptDef(F)) {
      O["kept"] = true;
      enqueue(Def);
    }
    if (auto *M = dyn_cast<CXXMethodDecl>(F)) {
      if (M->isVirtual()) O["virtual"] = true;
      if (!M->isStatic() && !isa<CXXConstructorDecl>(M)) O["method"] = true;
    }
    O["ret"] = ty(F->getReturnType());
    if (F->isTrivial()) O["trivial"] = true;
    if (!F->isExternallyVisible()) O["internal"] = fileOf(F->getLocation());
    return O;
  }
  void enqueue(const FunctionDecl *F) {
    if (F->isDependentContext() || F->isTemplated()) return;
    if (Queued.insert(F).second) Work.push_back(F);
  }

  // ---------------------------------------------------------------- types
  std::string ty(QualType Q) {
    if (Q.isNull()) return "void";
    QualType C = Q.getCanonicalType().getUnqualifiedType();
    std::string Key = C.getAsString();
    auto It = TyIds.find(Key);
    if (It != TyIds.end()) return It->second;
    std::string Id = "t" + std::to_string(TyIds.size());
    TyIds[Key] = Id;
    json::Object D;
    D["str"] = Q.getUnqualifiedType().getAsString();
    const Type *T = C.getTypePtr();
    auto size = [&](QualType X) -> int64_t {
      if (X->isDependentType() || X->isInstantiationDependentType() || X->isUndeducedType() ||
          X->isPlaceholderType() || X->isSizelessType() || X->isIncompleteType() || X->isFunctionType() ||
          X->isVoidType() || !X->isConstantSizeType())
        return -1;
      if (auto *RT = X->getAsRecordDecl())
        if (!RT->getDefinition() || RT->isInvalidDecl()) return -1;
      return Ctx.getTypeSizeInChars(X).getQuantity();
    };
    D["size"] = size(C);
    if (C->isVoidType()) D["k"] = "void";
    else if (C->isBooleanType()) D["k"] = "bool";
    else if (C->isNullPtrType()) D["k"] = "nullptr";
    else if (auto *ET = C->getAs<EnumType>()) {
      D["k"] = "int";
      QualType U = ET->getDecl()->getIntegerType();
      D["signed"] = U.isNull() ? true : U->isSignedIntegerType();
    } else if (C->isIntegerType()) {
      D["k"] = "int";
      D["signed"] = C->isSignedIntegerType();
    } else if (C->isRealFloatingType()) D["k"] = "float";
    else if (C->isPointerType() || C->isBlockPointerType()) {
      D["k"] = "ptr";
      QualType P = C->getPointeeType();
      D["pointee"] = P.getAsString();
      if (P->isFunctionType()) D["fn"] = true;
      else D["psize"] = size(P.getCanonicalType());
    } else if (C->isReferenceType()) {
      D["k"] = "ref";
      D["pointee"] = C->getPointeeType().getAsString();
    } else if (C->isMemberPointerType()) D["k"] = "memptr";
    else if (auto *AT = Ctx.getAsConstantArrayType(C)) {
      D["k"] = "array";
      D["elem"] = ty(AT->getElementType());
      D["n"] = (int64_t)AT->getZExtSize();
    } else if (auto *RD = C->getAsRecordDecl()) {
      D["k"] = "record";
      D["name"] = qname(RD);
      record(RD);
    } else if (C->isFunctionType()) D["k"] = "fn";
    else D["k"] = "other";
    Types[Id] = std::move(D);
    return Id;
  }

  void record(const RecordDecl *RD) {
    RD = RD->getDefinition();
    if (!RD || RD->isInvalidDecl() || RD->isDependentType()) return;
    if (!RecordsDone.insert(RD).second) return;
    json::Object R;
    const ASTRecordLayout &L = Ctx.getASTRecordLayout(RD);
    R["size"] = (int64_t)L.getSize().getQuantity();
    R["kept"] = keptLoc(RD->getLocation());
    json::Array Fields;
    for (const FieldDecl *FD : RD->fields()) {
      json::Object F;
      F["name"] = FD->getName().str();
      F["off"] = (int64_t)(L.getFieldOffset(FD->getFieldIndex()) / 8);
      F["ty"] = ty(FD->getType());
      if (FD->isBitField()) {
        F["bitoff"] = (int64_t)(L.getFieldOffset(FD->getFieldIndex()) % 8);
        F["bits"] = (int64_t)FD->getBitWidthValue();
      }
      Fields.push_back(std::move(F));
    }
    R["fields"] = std::move(Fields);
    if (auto *CRD = dyn_cast<CXXRecordDecl>(RD)) {
      json::Array Bases;
      for (auto &B : CRD->bases()) {
        auto *BD = B.getType()->getAsCXXRecordDecl();
        if (!BD || B.isVirtual()) continue;
        json::Object BO;
        BO["name"] = qname(BD);
        BO["off"] = (int64_t)L.getBaseClassOffset(BD).getQuantity();
        BO["ty"] = ty(B.getType());
        Bases.push_back(std::move(BO));
      }
      R["bases"] = std::move(Bases);
      R["polymorphic"] = CRD->isPolymorphic();
      if (auto *Dt = CRD->getDestructor()) {
        // its name only: a destructor is translated when code runs it, not because of a layout
        if (!CRD->hasTrivialDestructor()) R["dtor"] = fname(Dt);
      }
      // the final overrider of every virtual function, for dynamic dispatch on this class
      if (CRD->isPolymorphic() && keptLoc(CRD->getLocation())) {
        json::Object V;
        std::function<void(const CXXRecordDecl *)> visit = [&](const CXXRecordDecl *C) {
          for (auto *M : C->methods())
            if (M->isVirtual()) {
              auto *O = M->getCorrespondingMethodInClass(CRD);
              if (O && !O->isPureVirtual()) V[fname(M)] = callee(O);
            }
          for (auto &B : C->bases())
            if (auto *BD = B.getType()->getAsCXXRecordDecl()) visit(BD->getDefinition() ? BD->getDefinition() : BD);
        };
        visit(CRD);
        R["vtable"] = std::move(V);
      }
    }
    Records[qname(RD)] = std::move(R);
  }

  // ---------------------------------------------------------------- expressions
  json::Value unsupported(const Stmt *S, StringRef Why = "") {
    json::Object O;
    O["e"] = "unsupported";
    O["kind"] = S->getStmtClassName();
    if (!Why.empty()) O["why"] = Why.str();
    O["line"] = (int64_t)lineOf(S->getBeginLoc());
    return O;
  }
  std::string localName(const ValueDecl *D) {
    auto It = LocalNames.find(D);
    if (It != LocalNames.end()) return It->second;
    std::string N = D->getName().str();
    if (N.empty()) N = "anon";
    N += "_" + std::to_string(Fresh++);
    LocalNames[D] = N;
    return N;
  }
  json::Value global(const VarDecl *V) {
    if (GlobalsDone.insert(V).second) {
      json::Object G;
      G["name"] = mangle(GlobalDecl(V));
      G["q"] = qname(V);
      G["ty"] = ty(V->getType());
      G["kept"] = keptLoc(V->getLocation());
      if (G["kept"].getAsBoolean().value_or(false) && V->getInit()) G["init"] = expr(V->getInit());
      if (V->getType().isConstQualified()) {
        Expr::EvalResult R;
        if (V->getInit() && V->getInit()->EvaluateAsInt(R, Ctx)) G["const"] = num(R.Val.getInt());
      }
      Globals.push_back(std::move(G));
    }
    json::Object O;
    O["e"] = "global";
    O["name"] = mangle(GlobalDecl(V));
    O["ty"] = ty(V->getType());
    return O;
  }
  json::Array args(ArrayRef<const Expr *> A) {
    json::Array R;
    for (auto *E : A) R.push_back(expr(E));
    return R;
  }
  json::Array args(const CallExpr *C, unsigned From = 0) {
    json::Array R;
    for (unsigned I = From; I < C->getNumArgs(); ++I) R.push_back(expr(C->getArg(I)));
    return R;
  }

  json::Value expr(const Expr *E) {
    json::Object O;
    O["ty"] = ty(E->getType());
    O["cat"] = E->isPRValue() ? "pr" : (E->isLValue() ? "l" : "x");
    if (auto *X = dyn_cast<IntegerLiteral>(E)) {
      O["e"] = "int";
      O["v"] = num(X->getValue(), false);
    } else if (auto *X = dyn_cast<CharacterLiteral>(E)) {
      O["e"] = "int";
      O["v"] = (int64_t)X->getValue();
    } else if (auto *X = dyn_cast<CXXBoolLiteralExpr>(E)) {
      O["e"] = "bool";
      O["v"] = X->getValue();
    } else if (auto *X = dyn_cast<FloatingLiteral>(E)) {
      O["e"] = "float";
      O["v"] = X->getValueAsApproximateDouble();
    } else if (auto *X = dyn_cast<StringLiteral>(E)) {
      O["e"] = "str";
      O["v"] = X->getBytes().str();
    } else if (isa<CXXNullPtrLiteralExpr>(E) || isa<GNUNullExpr>(E)) {
      O["e"] = "null";
    } else if (auto *X = dyn_cast<ConstantExpr>(E)) {
      Expr::EvalResult R;
      if (X->getType()->isIntegralOrEnumerationType() && X->EvaluateAsInt(R, Ctx)) {
        O["e"] = "int";
        O["v"] = num(R.Val.getInt());
      } else
        return expr(X->getSubExpr());
    } else if (auto *X = dyn_cast<ParenExpr>(E)) {
      return expr(X->getSubExpr());
    } else if (auto *X = dyn_cast<DeclRefExpr>(E)) {
      const ValueDecl *D = X->getDecl();
      if (auto *EC = dyn_cast<EnumConstantDecl>(D)) {
        O["e"] = "int";
        O["v"] = num(EC->getInitVal());
      } else if (auto *F = dyn_cast<FunctionDecl>(D)) {
        O["e"] = "fn";
        O["callee"] = callee(F);
      } else if (auto *V = dyn_cast<VarDecl>(D); V && Lambda && Caps.count(V)) {
        // a variable the lambda captured: the closure's field
        return captureField(Caps[V], V->getType().getNonReferenceType(), V->getName());
      } else if (auto *V = dyn_cast<VarDecl>(D)) {
        if (V->hasLocalStorage() || (V->isStaticLocal() && false)) {
          O["e"] = "local";
          O["name"] = localName(V);
          O["ref"] = V->getType()->isReferenceType();
        } else {
          json::Value G = global(V);
          G.getAsObject()->insert({"cat", O["cat"]});
          G.getAsObject()->insert({"ref", V->getType()->isReferenceType()});
          return G;
        }
      } else if (auto *B = dyn_cast<BindingDecl>(D)) {
        return expr(B->getBinding());
      } else
        return unsupported(E, "declref to " + std::string(D->getDeclKindName()));
    } else if (auto *X = dyn_cast<MemberExpr>(E)) {
      const ValueDecl *D = X->getMemberDecl();
      if (auto *FD = dyn_cast<FieldDecl>(D)) {
        O["e"] = "field";
        O["base"] = expr(X->getBase());
        O["arrow"] = X->isArrow();
        O["name"] = FD->getName().str();
        const RecordDecl *RD = FD->getParent();
        record(RD);
        O["rec"] = qname(RD);
        const ASTRecordLayout &L = Ctx.getASTRecordLayout(RD);
        O["off"] = (int64_t)(L.getFieldOffset(FD->getFieldIndex()) / 8);
        O["ref"] = FD->getType()->isReferenceType();
        if (FD->isBitField()) {
          O["bitoff"] = (int64_t)(L.getFieldOffset(FD->getFieldIndex()) % 8);
          O["bits"] = (int64_t)FD->getBitWidthValue();
        }
      } else if (auto *V = dyn_cast<VarDecl>(D)) {
        return global(V);
      } else if (auto *EC = dyn_cast<EnumConstantDecl>(D)) {
        O["e"] = "int";
        O["v"] = num(EC->getInitVal());
      } else
        return unsupported(E, "member " + std::string(D->getDeclKindName()));
    } else if (auto *X = dyn_cast<CastExpr>(E)) {
      O["e"] = "cast";
      O["kind"] = X->getCastKindName();
      O["sub"] = expr(X->getSubExpr());
      if (X->getCastKind() == CK_DerivedToBase || X->getCastKind() == CK_UncheckedDerivedToBase ||
          X->getCastKind() == CK_BaseToDerived) {
        // the byte offset of the base inside the derived object
        QualType From = X->getSubExpr()->getType(), To = X->getType();
        if (From->isPointerType()) From = From->getPointeeType();
        if (To->isPointerType()) To = To->getPointeeType();
        auto *FR = From->getAsCXXRecordDecl(), *TR = To->getAsCXXRecordDecl();
        if (X->getCastKind() == CK_BaseToDerived) std::swap(FR, TR);
        int64_t Off = 0;
        if (FR && TR && FR->getDefinition()) {
          CXXBasePaths Paths;
          if (FR->isDerivedFrom(TR, Paths)) {
            for (auto &El : Paths.front()) {
              auto *B = El.Base->getType()->getAsCXXRecordDecl();
              if (El.Base->isVirtual()) {
                O["virtualBase"] = true;
                break;
              }
              Off += Ctx.getASTRecordLayout(El.Class).getBaseClassOffset(B).getQuantity();
            }
          }
        }
        O["off"] = X->getCastKind() == CK_BaseToDerived ? -Off : Off;
      }
      if (auto *C = dyn_cast<CXXNamedCastExpr>(X)) O["named"] = C->getCastName();
      if (X->getCastKind() == CK_ConstructorConversion || X->getCastKind() == CK_UserDefinedConversion)
        O["conv"] = true;
    } else if (auto *X = dyn_cast<UnaryOperator>(E)) {
      O["e"] = "un";
      O["op"] = UnaryOperator::getOpcodeStr(X->getOpcode()).str();
      O["postfix"] = X->isPostfix();
      O["sub"] = expr(X->getSubExpr());
    } else if (auto *X = dyn_cast<CompoundAssignOperator>(E)) {
      O["e"] = "bin";
      O["op"] = BinaryOperator::getOpcodeStr(X->getOpcode()).str();
      O["l"] = expr(X->getLHS());
      O["r"] = expr(X->getRHS());
      O["compTy"] = ty(X->getComputationResultType());
    } else if (auto *X = dyn_cast<BinaryOperator>(E)) {
      O["e"] = "bin";
      O["op"] = BinaryOperator::getOpcodeStr(X->getOpcode()).str();
      O["l"] = expr(X->getLHS());
      O["r"] = expr(X->getRHS());
    } else if (auto *X = dyn_cast<ConditionalOperator>(E)) {
      O["e"] = "cond";
      O["c"] = expr(X->getCond());
      O["t"] = expr(X->getTrueExpr());
      O["f"] = expr(X->getFalseExpr());
    } else if (auto *X = dyn_cast<ArraySubscriptExpr>(E)) {
      O["e"] = "index";
      O["base"] = expr(X->getBase());
      O["idx"] = expr(X->getIdx());
      O["elem"] = ty(X->getType());
    } else if (auto *X = dyn_cast<UnaryExprOrTypeTraitExpr>(E)) {
      Expr::EvalResult R;
      if (X->EvaluateAsInt(R, Ctx)) {
        O["e"] = "int";
        O["v"] = num(R.Val.getInt());
      } else
        return unsupported(E, "sizeof of a non-constant");
    } else if (auto *X = dyn_cast<CXXMemberCallExpr>(E)) {
      O["e"] = "call";
      const FunctionDecl *F = X->getMethodDecl();
      if (!F) return unsupported(E, "call through a member pointer");
      O["callee"] = callee(F);
      O["obj"] = expr(X->getImplicitObjectArgument());
      if (auto *ME = dyn_cast<MemberExpr>(X->getCallee()->IgnoreParens())) {
        O["arrow"] = ME->isArrow();
        if (ME->hasQualifier()) O["qualified"] = true; // no virtual dispatch
      }
      O["args"] = args(X);
    } else if (auto *X = dyn_cast<CXXOperatorCallExpr>(E)) {
      O["e"] = "call";
      const FunctionDecl *F = X->getDirectCallee();
      if (!F) return unsupported(E, "operator call without a direct callee");
      O["callee"] = callee(F);
      O["op"] = getOperatorSpelling(X->getOperator());
      if (isa<CXXMethodDecl>(F) && !cast<CXXMethodDecl>(F)->isStatic()) {
        O["obj"] = expr(X->getArg(0));
        O["arrow"] = false;
        O["args"] = args(X, 1);
      } else
        O["args"] = args(X);
    } else if (auto *X = dyn_cast<CUDAKernelCallExpr>(E)) {
      return unsupported(E);
    } else if (auto *X = dyn_cast<CallExpr>(E)) {
      O["e"] = "call";
      if (const FunctionDecl *F = X->getDirectCallee()) {
        O["callee"] = callee(F);
        if (F->getBuiltinID()) O["builtin"] = (int64_t)F->getBuiltinID();
      } else {
        O["e"] = "icall";
        O["fnptr"] = expr(X->getCallee());
      }
      O["args"] = args(X);
    } else if (auto *X = dyn_cast<CXXConstructExpr>(E)) {
      O["e"] = "construct";
      O["callee"] = callee(X->getConstructor());
      O["args"] = args(ArrayRef<const Expr *>(X->getArgs(), X->getNumArgs()));
      O["elidable"] = X->isElidable();
      O["zero"] = X->requiresZeroInitialization();
      if (X->getConstructor()->isTrivial() && X->getNumArgs() == 1) O["trivialCopy"] = true;
      if (X->getConstructor()->isTrivial() && X->getNumArgs() == 0) O["trivialDefault"] = true;
    } else if (auto *X = dyn_cast<CXXNewExpr>(E)) {
      O["e"] = "new";
      if (auto *ON = X->getOperatorNew()) O["opnew"] = callee(ON);
      json::Array PA;
      for (auto *P : X->placement_arguments()) PA.push_back(expr(P));
      O["placement"] = std::move(PA);
      O["array"] = X->isArray();
      if (X->isArray() && X->getArraySize()) O["count"] = expr(*X->getArraySize());
      O["alloc"] = ty(X->getAllocatedType());
      if (X->hasInitializer()) O["init"] = expr(X->getInitializer());
      O["reserved"] = X->getOperatorNew() && X->getOperatorNew()->isReservedGlobalPlacementOperator();
    } else if (auto *X = dyn_cast<CXXDeleteExpr>(E)) {
      O["e"] = "delete";
      O["arg"] = expr(X->getArgument());
      O["array"] = X->isArrayForm();
      if (auto *OD = X->getOperatorDelete()) O["opdelete"] = callee(OD);
      QualType DT = X->getDestroyedType();
      if (auto *RD = DT->getAsCXXRecordDecl())
        if (auto *Dt = RD->getDestructor(); Dt && !RD->hasTrivialDestructor()) O["dtor"] = callee(Dt);
    } else if (isa<CXXThisExpr>(E) && Lambda && ThisCap) {
      // the enclosing `this`, captured: load it from the closure
      O["e"] = "cast";
      O["kind"] = "LValueToRValue";
      O["sub"] = captureField(ThisCap, E->getType(), "this");
    } else if (isa<CXXThisExpr>(E)) {
      O["e"] = "this";
    } else if (auto *X = dyn_cast<CXXDefaultArgExpr>(E)) {
      return expr(X->getExpr());
    } else if (auto *X = dyn_cast<CXXDefaultInitExpr>(E)) {
      return expr(X->getExpr());
    } else if (auto *X = dyn_cast<MaterializeTemporaryExpr>(E)) {
      O["e"] = "temp";
      O["sub"] = expr(X->getSubExpr());
      O["extended"] = X->getExtendingDecl() != nullptr;
    } else if (auto *X = dyn_cast<CXXBindTemporaryExpr>(E)) {
      O["e"] = "bindtemp";
      O["sub"] = expr(X->getSubExpr());
      if (auto *Dt = X->getTemporary()->getDestructor()) O["dtor"] = callee(Dt);
    } else if (auto *X = dyn_cast<ExprWithCleanups>(E)) {
      O["e"] = "cleanups";
      O["sub"] = expr(X->getSubExpr());
    } else if (auto *X = dyn_cast<InitListExpr>(E)) {
      O["e"] = "initlist";
      if (X->isTransparent()) return expr(X->getInit(0));
      json::Array I;
      for (unsigned K = 0; K < X->getNumInits(); ++K) I.push_back(expr(X->getInit(K)));
      O["inits"] = std::move(I);
      if (auto *RD = X->getType()->getAsRecordDecl()) {
        record(RD);
        O["rec"] = qname(RD);
        if (X->getInitializedFieldInUnion()) O["unionField"] = X->getInitializedFieldInUnion()->getName().str();
      }
    } else if (isa<ImplicitValueInitExpr>(E) || isa<CXXScalarValueInitExpr>(E)) {
      O["e"] = "zero";
    } else if (auto *X = dyn_cast<CXXStdInitializerListExpr>(E)) {
      O["e"] = "stdinitlist";
      O["sub"] = expr(X->getSubExpr());
    } else if (auto *X = dyn_cast<LambdaExpr>(E)) {
      O["e"] = "lambda";
      const CXXRecordDecl *LC = X->getLambdaClass();
      record(LC);
      O["rec"] = qname(LC);
      json::Array Caps;
      unsigned K = 0;
      auto FI = LC->field_begin();
      for (auto *Init : X->capture_inits()) {
        json::Object C;
        if (FI != LC->field_end()) {
          C["off"] = (int64_t)(Ctx.getASTRecordLayout(LC).getFieldOffset(FI->getFieldIndex()) / 8);
          C["ty"] = ty(FI->getType());
          ++FI;
        }
        C["init"] = Init ? expr(Init) : json::Value(nullptr);
        Caps.push_back(std::move(C));
        ++K;
      }
      O["captures"] = std::move(Caps);
      if (auto *CallOp = LC->getLambdaCallOperator()) {
        O["call"] = callee(CallOp);
        if (auto *Tmpl = LC->getDependentLambdaCallOperator())
          for (auto *Spec : Tmpl->specializations()) enqueue(Spec);
      }
    } else if (auto *X = dyn_cast<PredefinedExpr>(E)) {
      O["e"] = "str";
      O["v"] = X->getFunctionName() ? X->getFunctionName()->getString().str() : "";
    } else if (auto *X = dyn_cast<SourceLocExpr>(E)) {
      O["e"] = "int";
      O["v"] = 0;
    } else if (auto *X = dyn_cast<OpaqueValueExpr>(E)) {
      if (X->getSourceExpr()) return expr(X->getSourceExpr());
      return unsupported(E, "opaque value");
    } else if (auto *X = dyn_cast<TypeTraitExpr>(E)) {
      if (X->isValueDependent()) return unsupported(E, "dependent type trait");
      O["e"] = "bool";
      O["v"] = X->getBoolValue();
    } else if (auto *X = dyn_cast<VAArgExpr>(E)) {
      // the next variadic argument
      O["e"] = "vaarg";
      O["ap"] = expr(X->getSubExpr());
    } else if (auto *X = dyn_cast<CXXNoexceptExpr>(E)) {
      O["e"] = "bool";
      O["v"] = X->getValue();
    } else if (auto *X = dyn_cast<SubstNonTypeTemplateParmExpr>(E)) {
      return expr(X->getReplacement());
    } else if (auto *X = dyn_cast<CXXInheritedCtorInitExpr>(E)) {
      // `using Base::Base`: the base constructor, given the enclosing constructor's parameters
      O["e"] = "inheritedCtor";
      O["callee"] = callee(X->getConstructor());
    } else if (auto *X = dyn_cast<OffsetOfExpr>(E)) {
      Expr::EvalResult R;
      if (!X->EvaluateAsInt(R, Ctx)) return unsupported(E, "offsetof of a non-constant");
      O["e"] = "int";
      O["v"] = num(R.Val.getInt());
    } else if (auto *X = dyn_cast<CXXPseudoDestructorExpr>(E)) {
      // `p->~T()` for a scalar T: nothing but the base's evaluation
      O["e"] = "pseudoDtor";
      O["base"] = expr(X->getBase());
    } else if (auto *X = dyn_cast<AtomicExpr>(E)) {
      O["e"] = "atomic";
      O["op"] = X->getOpAsString().str();
      O["ptr"] = expr(X->getPtr());
      json::Array A;
      // sub-expressions in order PTR, ORDER, VAL1, ORDER_FAIL, VAL2, WEAK: the values only
      for (unsigned K = 2; K < X->getNumSubExprs(); ++K) {
        if (K == 3) continue;
        A.push_back(expr(X->getSubExprs()[K]));
      }
      O["vals"] = std::move(A);
      O["elem"] = ty(X->getPtr()->getType()->getPointeeType());
    } else if (auto *X = dyn_cast<ArrayInitLoopExpr>(E)) {
      return unsupported(E);
    } else
      return unsupported(E);
    return O;
  }

  // ---------------------------------------------------------------- statements
  json::Value var(const VarDecl *V) {
    json::Object O;
    O["s"] = "var";
    O["name"] = localName(V);
    O["ty"] = ty(V->getType());
    O["ref"] = V->getType()->isReferenceType();
    O["static"] = V->isStaticLocal();
    if (V->getInit()) O["init"] = expr(V->getInit());
    if (auto *RD = V->getType()->getAsCXXRecordDecl())
      if (auto *Dt = RD->getDestructor(); Dt && !RD->hasTrivialDestructor() && !V->getType()->isReferenceType())
        O["dtor"] = callee(Dt);
    if (auto *DD = dyn_cast<DecompositionDecl>(V)) {
      json::Array B;
      for (auto *BD : DD->bindings()) {
        json::Object BO;
        BO["name"] = BD->getName().str();
        if (BD->getHoldingVar()) BO["holding"] = var(BD->getHoldingVar());
        B.push_back(std::move(BO));
      }
      O["bindings"] = std::move(B);
    }
    return O;
  }
  json::Value stmt(const Stmt *S) {
    json::Object O;
    if (!S) {
      O["s"] = "skip";
      return O;
    }
    O["line"] = (int64_t)lineOf(S->getBeginLoc());
    if (false) {
      O["s"] = "skip";
    } else if (auto *X = dyn_cast<CompoundStmt>(S)) {
      O["s"] = "block";
      json::Array B;
      for (auto *C : X->body()) B.push_back(stmt(C));
      O["body"] = std::move(B);
    } else if (auto *X = dyn_cast<DeclStmt>(S)) {
      O["s"] = "decls";
      json::Array B;
      for (auto *D : X->decls()) {
        if (auto *V = dyn_cast<VarDecl>(D)) B.push_back(var(V));
      }
      O["decls"] = std::move(B);
    } else if (auto *X = dyn_cast<ReturnStmt>(S)) {
      O["s"] = "return";
      if (X->getRetValue()) O["value"] = expr(X->getRetValue());
      if (auto *N = X->getNRVOCandidate()) O["nrvo"] = localName(N);
    } else if (auto *X = dyn_cast<IfStmt>(S)) {
      O["s"] = "if";
      if (X->isConstexpr()) {
        // only the branch the instantiation took
        bool B = false;
        if (X->getCond()->EvaluateAsBooleanCondition(B, Ctx)) {
          if (B) return stmt(X->getThen());
          if (X->getElse()) return stmt(X->getElse());
          O["s"] = "skip";
          return O;
        }
      }
      if (X->getInit()) O["init"] = stmt(X->getInit());
      if (X->getConditionVariable()) O["condvar"] = var(X->getConditionVariable());
      O["cond"] = expr(X->getCond());
      O["then"] = stmt(X->getThen());
      if (X->getElse()) O["else"] = stmt(X->getElse());
    } else if (auto *X = dyn_cast<WhileStmt>(S)) {
      O["s"] = "while";
      if (X->getConditionVariable()) O["condvar"] = var(X->getConditionVariable());
      O["cond"] = expr(X->getCond());
      O["body"] = stmt(X->getBody());
    } else if (auto *X = dyn_cast<DoStmt>(S)) {
      O["s"] = "do";
      O["cond"] = expr(X->getCond());
      O["body"] = stmt(X->getBody());
    } else if (auto *X = dyn_cast<ForStmt>(S)) {
      O["s"] = "for";
      if (X->getInit()) O["init"] = stmt(X->getInit());
      if (X->getConditionVariable()) O["condvar"] = var(X->getConditionVariable());
      if (X->getCond()) O["cond"] = expr(X->getCond());
      if (X->getInc()) O["inc"] = expr(X->getInc());
      O["body"] = stmt(X->getBody());
    } else if (auto *X = dyn_cast<CXXForRangeStmt>(S)) {
      // Clang's own desugaring: init; auto &&__range = ...; auto __begin = ..., __end = ...;
      // for (; __begin != __end; ++__begin) { T x = *__begin; body }
      O["s"] = "for";
      json::Array Init;
      if (X->getInit()) Init.push_back(stmt(X->getInit()));
      Init.push_back(stmt(X->getRangeStmt()));
      Init.push_back(stmt(X->getBeginStmt()));
      Init.push_back(stmt(X->getEndStmt()));
      json::Object IB;
      IB["s"] = "block";
      IB["body"] = std::move(Init);
      IB["line"] = O["line"];
      IB["noscope"] = true;
      O["init"] = std::move(IB);
      O["cond"] = expr(X->getCond());
      O["inc"] = expr(X->getInc());
      json::Object Body;
      Body["s"] = "block";
      json::Array BB;
      BB.push_back(stmt(X->getLoopVarStmt()));
      BB.push_back(stmt(X->getBody()));
      Body["body"] = std::move(BB);
      Body["line"] = O["line"];
      O["body"] = std::move(Body);
    } else if (auto *X = dyn_cast<SwitchStmt>(S)) {
      O["s"] = "switch";
      if (X->getInit()) O["init"] = stmt(X->getInit());
      if (X->getConditionVariable()) O["condvar"] = var(X->getConditionVariable());
      O["cond"] = expr(X->getCond());
      O["body"] = stmt(X->getBody());
    } else if (auto *X = dyn_cast<CaseStmt>(S)) {
      O["s"] = "case";
      Expr::EvalResult R;
      if (X->getLHS()->EvaluateAsInt(R, Ctx)) O["v"] = num(R.Val.getInt());
      O["sub"] = stmt(X->getSubStmt());
    } else if (auto *X = dyn_cast<DefaultStmt>(S)) {
      O["s"] = "default";
      O["sub"] = stmt(X->getSubStmt());
    } else if (isa<BreakStmt>(S)) {
      O["s"] = "break";
    } else if (isa<ContinueStmt>(S)) {
      O["s"] = "continue";
    } else if (isa<NullStmt>(S)) {
      O["s"] = "skip";
    } else if (auto *X = dyn_cast<CXXTryStmt>(S)) {
      // exceptions are not modeled: the try block runs, a throw stops the run
      return stmt(X->getTryBlock());
    } else if (auto *X = dyn_cast<AttributedStmt>(S)) {
      return stmt(X->getSubStmt());
    } else if (auto *X = dyn_cast<Expr>(S)) {
      O["s"] = "expr";
      O["e"] = expr(X);
    } else {
      O["s"] = "unsupported";
      O["kind"] = S->getStmtClassName();
    }
    return O;
  }

  // ---------------------------------------------------------------- functions
  void function(const FunctionDecl *F) {
    LocalNames.clear();
    Fresh = 0;
    Caps.clear();
    ThisCap = nullptr;
    Lambda = nullptr;
    if (auto *M = dyn_cast<CXXMethodDecl>(F))
      if (M->getParent()->isLambda()) {
        Lambda = M->getParent();
        Lambda->getCaptureFields(Caps, ThisCap);
      }
    json::Object O;
    O["name"] = fname(F);
    O["q"] = qname(F);
    const FunctionDecl *Pat = F->getTemplateInstantiationPattern();
    SourceLocation L = (Pat ? Pat : F)->getLocation();
    if (F->isImplicit())
      if (auto *M = dyn_cast<CXXMethodDecl>(F)) L = M->getParent()->getLocation();
    O["file"] = fileOf(L);
    O["line"] = (int64_t)lineOf((Pat ? Pat : F)->getBeginLoc());
    O["end"] = (int64_t)lineOf((Pat ? Pat : F)->getEndLoc());
    O["implicit"] = F->isImplicit();
    if (!F->isExternallyVisible()) O["internal"] = fileOf(F->getLocation());
    if (F->isTrivial()) O["trivial"] = true;
    O["ret"] = ty(F->getReturnType());
    std::string Sig;
    llvm::raw_string_ostream SS(Sig);
    F->printQualifiedName(SS);
    SS << "(";
    for (unsigned I = 0; I < F->getNumParams(); ++I) SS << (I ? ", " : "") << F->getParamDecl(I)->getType().getAsString();
    SS << ")";
    O["sig"] = SS.str();
    json::Array Ps;
    for (auto *P : F->parameters()) {
      json::Object PO;
      PO["name"] = localName(P);
      PO["ty"] = ty(P->getType());
      PO["ref"] = P->getType()->isReferenceType();
      Ps.push_back(std::move(PO));
    }
    O["params"] = std::move(Ps);
    if (auto *M = dyn_cast<CXXMethodDecl>(F)) {
      if (!M->isStatic()) {
        O["this"] = qname(M->getParent());
        record(M->getParent());
      }
      if (M->isVirtual()) O["virtual"] = true;
    }
    if (auto *C = dyn_cast<CXXConstructorDecl>(F)) {
      O["kind"] = "ctor";
      json::Array Inits;
      for (auto *I : C->inits()) {
        json::Object IO;
        if (I->isMemberInitializer()) {
          auto *FD = I->getMember();
          IO["field"] = FD->getName().str();
          IO["off"] = (int64_t)(Ctx.getASTRecordLayout(FD->getParent()).getFieldOffset(FD->getFieldIndex()) / 8);
          IO["ty"] = ty(FD->getType());
          IO["ref"] = FD->getType()->isReferenceType();
          if (FD->isBitField()) {
            IO["bitoff"] = (int64_t)(Ctx.getASTRecordLayout(FD->getParent()).getFieldOffset(FD->getFieldIndex()) % 8);
            IO["bits"] = (int64_t)FD->getBitWidthValue();
          }
        } else if (I->isBaseInitializer()) {
          auto *B = I->getBaseClass()->getAsCXXRecordDecl();
          IO["base"] = qname(B);
          IO["off"] = (int64_t)(I->isBaseVirtual()
                                    ? Ctx.getASTRecordLayout(C->getParent()).getVBaseClassOffset(B)
                                    : Ctx.getASTRecordLayout(C->getParent()).getBaseClassOffset(B))
                          .getQuantity();
          IO["ty"] = ty(QualType(I->getBaseClass(), 0));
        } else if (I->isDelegatingInitializer()) {
          IO["delegating"] = true;
          IO["off"] = 0;
          IO["ty"] = ty(Ctx.getCanonicalTagType(C->getParent()));
        } else
          IO["unsupported"] = true;
        if (I->getInit()) IO["init"] = expr(I->getInit());
        Inits.push_back(std::move(IO));
      }
      O["inits"] = std::move(Inits);
      if (C->getParent()->isPolymorphic()) O["vptr"] = qname(C->getParent());
    } else if (auto *D = dyn_cast<CXXDestructorDecl>(F)) {
      O["kind"] = "dtor";
      // what CodeGen adds after the body: fields' destructors in reverse, then bases'
      const CXXRecordDecl *RD = D->getParent();
      const ASTRecordLayout &L = Ctx.getASTRecordLayout(RD);
      json::Array After;
      std::vector<json::Object> Fs;
      for (const FieldDecl *FD : RD->fields()) {
        QualType FT = FD->getType();
        if (auto *FR = FT->getAsCXXRecordDecl())
          if (auto *Dt = FR->getDestructor(); Dt && !FR->hasTrivialDestructor()) {
            json::Object A;
            A["off"] = (int64_t)(L.getFieldOffset(FD->getFieldIndex()) / 8);
            A["dtor"] = callee(Dt);
            A["what"] = FD->getName().str();
            Fs.push_back(std::move(A));
          }
      }
      for (auto It = Fs.rbegin(); It != Fs.rend(); ++It) After.push_back(std::move(*It));
      std::vector<json::Object> Bs;
      for (auto &B : RD->bases()) {
        auto *BD = B.getType()->getAsCXXRecordDecl();
        if (!BD || B.isVirtual()) continue;
        if (auto *Dt = BD->getDestructor(); Dt && !BD->hasTrivialDestructor()) {
          json::Object A;
          A["off"] = (int64_t)L.getBaseClassOffset(BD).getQuantity();
          A["dtor"] = callee(Dt);
          A["what"] = qname(BD);
          Bs.push_back(std::move(A));
        }
      }
      for (auto It = Bs.rbegin(); It != Bs.rend(); ++It) After.push_back(std::move(*It));
      O["after"] = std::move(After);
      if (RD->isPolymorphic()) O["vptr"] = qname(RD);
    } else
      O["kind"] = isa<CXXMethodDecl>(F) && !cast<CXXMethodDecl>(F)->isStatic() ? "method" : "function";
    if (F->hasBody()) O["body"] = stmt(F->getBody());
    Functions.push_back(std::move(O));
  }

  void collect(DeclContext *DC) {
    for (Decl *D : DC->decls()) {
      if (isa<NamespaceDecl>(D) || isa<LinkageSpecDecl>(D)) {
        collect(cast<DeclContext>(D));
        continue;
      }
      if (!keptLoc(D->getLocation())) continue;
      if (auto *FT = dyn_cast<FunctionTemplateDecl>(D)) {
        for (auto *Spec : FT->specializations())
          if (Spec->hasBody()) enqueue(Spec);
        continue;
      }
      if (auto *F = dyn_cast<FunctionDecl>(D)) {
        if (F->doesThisDeclarationHaveABody() && !F->isDependentContext()) enqueue(F);
        continue;
      }
      if (auto *RD = dyn_cast<CXXRecordDecl>(D)) {
        if (RD->isDependentContext() || !RD->hasDefinition()) continue;
        record(RD);
        for (auto *M : RD->decls()) {
          if (auto *MF = dyn_cast<FunctionDecl>(M)) {
            if (MF->doesThisDeclarationHaveABody() && !MF->isDependentContext()) enqueue(MF);
          } else if (auto *MT = dyn_cast<FunctionTemplateDecl>(M)) {
            for (auto *Spec : MT->specializations())
              if (Spec->hasBody()) enqueue(Spec);
          } else if (auto *NR = dyn_cast<CXXRecordDecl>(M)) {
            if (!NR->isDependentContext() && NR->hasDefinition())
              for (auto *MM : NR->methods())
                if (MM->doesThisDeclarationHaveABody()) enqueue(MM);
          }
        }
      }
    }
  }

  void run() {
    collect(Ctx.getTranslationUnitDecl());
    while (!Work.empty()) {
      const FunctionDecl *F = Work.front();
      Work.pop_front();
      function(F);
    }
    json::Object Out;
    Out["functions"] = std::move(Functions);
    Out["types"] = std::move(Types);
    Out["records"] = std::move(Records);
    Out["globals"] = std::move(Globals);
    llvm::outs() << llvm::formatv("{0:1}", json::Value(std::move(Out)));
  }
};

struct Consumer : ASTConsumer {
  void HandleTranslationUnit(ASTContext &Ctx) override { IR(Ctx).run(); }
};
struct Action : ASTFrontendAction {
  std::unique_ptr<ASTConsumer> CreateASTConsumer(CompilerInstance &, StringRef) override {
    return std::make_unique<Consumer>();
  }
};
} // namespace

// cpp2lean-ir <keep>[,<keep>...] <file.cpp> -- <compiler args>
int main(int argc, const char **argv) {
  std::string K = argv[1];
  if (auto Bar = K.find('|'); Bar != std::string::npos) {
    std::string F = K.substr(Bar + 1);
    K = K.substr(0, Bar);
    size_t P = 0;
    while (true) {
      size_t Q = F.find(',', P);
      Follow.push_back(F.substr(P, Q == std::string::npos ? std::string::npos : Q - P));
      if (Q == std::string::npos) break;
      P = Q + 1;
    }
  }
  size_t P = 0;
  while (true) {
    size_t Q = K.find(',', P);
    Keep.push_back(K.substr(P, Q == std::string::npos ? std::string::npos : Q - P));
    if (Q == std::string::npos) break;
    P = Q + 1;
  }
  std::vector<std::string> Args;
  for (int I = 4; I < argc; ++I) Args.push_back(argv[I]);
  tooling::FixedCompilationDatabase DB(".", Args);
  tooling::ClangTool Tool(DB, {argv[2]});
  return Tool.run(tooling::newFrontendActionFactory<Action>().get());
}
