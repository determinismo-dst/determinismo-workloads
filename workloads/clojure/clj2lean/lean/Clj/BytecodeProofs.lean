import Clj.Bytecode
import Clj.Classfile
import Clj.CompilerState

/-! Kernel-checked facts about the real class-file encoder.

These pin the two correctness properties the earlier bug probes found broken: the high 32 bits of
a `long` constant, and JVM modified UTF-8 (NUL as `C0 80`, supplementary characters as CESU-8
surrogates). The encoded classes are also loaded and run on the JVM by `tests/bytecode_diff.py`. -/

set_option maxRecDepth 10000

namespace Clj

theorem litOfExpr_nil :
    litOfExpr (.jobj "clojure.lang.Compiler.NilExpr" []) = some .nil := by
  rfl

theorem litOfExpr_number :
    litOfExpr (.jobj "clojure.lang.Compiler.NumberExpr" [("n", .long 42), ("id", .long 0)]) =
      some (.long 42) := by
  rfl

theorem litOfExpr_string :
    litOfExpr (.jobj "clojure.lang.Compiler.StringExpr" [("str", .str "hi")]) =
      some (.str "hi") := by
  rfl

theorem classBytes_nil_magic :
    (classBytes .nil).take 4 = [0xCA, 0xFE, 0xBA, 0xBE] := by
  rfl

theorem classBytes_long_magic :
    (classBytes (.long 42)).take 4 = [0xCA, 0xFE, 0xBA, 0xBE] := by
  rfl

theorem cpLong_big_high_word :
    cpLong 4294967296 = u1 5 ++ u4 1 ++ u4 0 := by
  rfl

theorem cpLong_42 :
    cpLong 42 = u1 5 ++ u4 0 ++ u4 42 := by
  rfl

theorem utf8Bytes_ascii : utf8Bytes "hi" = [104, 105] := by
  rfl

theorem utf8Bytes_nul_modified : utf8Bytes "\x00" = [0xC0, 0x80] := by
  rfl

theorem utf8Bytes_emoji_cesu8 :
    utf8Bytes "😀" = [0xED, 0xA0, 0xBD, 0xED, 0xB8, 0x80] := by
  rfl

theorem codeFromAsmCalls_nilBody :
    codeFromAsmCalls
      ["visitCode", "mark", "visitLineNumber 1", "visitInsn ACONST_NULL", "mark",
       "visitLocalVariable this Ljava/lang/Object; nil nil nil 0", "returnValue",
       "endMethod"] = [0x01, 0xB0] := by
  rfl

theorem fnMethodClass_magic (calls : List String) :
    (fnMethodClassBytes calls).take 4 = [0xCA, 0xFE, 0xBA, 0xBE] := by
  rfl

theorem constFnClass_magic (n : Nat) :
    (constFnClassBytes n).take 4 = [0xCA, 0xFE, 0xBA, 0xBE] := by
  rfl

theorem objExprClassBytesFromCalls_magic (name : String) (calls : List String) :
    (objExprClassBytesFromCalls name calls).take 4 = [0xCA, 0xFE, 0xBA, 0xBE] := by
  rfl

theorem objExprClass_magic (name : String) :
    (objExprClassBytes name).take 4 = [0xCA, 0xFE, 0xBA, 0xBE] := by
  rfl

theorem objExprClass_length : (objExprClassBytes "clj/lean/Probe").length = 479 := by
  rfl

theorem fnMethodClassBytesNamed_magic (name : String) (calls : List String) :
    (fnMethodClassBytesNamed name calls).take 4 = [0xCA, 0xFE, 0xBA, 0xBE] := by
  rfl

theorem typeDescriptor_void : typeDescriptor (.str "void") = "V" := by
  rfl

theorem typeDescriptor_absent : typeDescriptor (.nil) = "Ljava/lang/Object;" := by
  rfl

theorem methodDescriptor_reifyInvoke :
    methodDescriptor (.str "invoke") .nil (.jarray []) = "()Ljava/lang/Object;" := by
  rfl

theorem methodDescriptor_deftypeValAt :
    methodDescriptor (.str "valAt") .nil (.jarray [.nil]) =
      "(Ljava/lang/Object;)Ljava/lang/Object;" := by
  rfl

theorem methodDescOf_methodValue (name ret args : Value) :
    methodDescOf (methodValue name ret args) = methodDescriptor name ret args := by
  rfl

#print axioms typeDescriptor_void
#print axioms typeDescriptor_absent
#print axioms methodDescriptor_reifyInvoke
#print axioms methodDescriptor_deftypeValAt
#print axioms methodDescOf_methodValue

theorem asmClassBytes_magic (calls : List String) (consts : List Nat) :
    (asmClassBytes "clj/lean/Asm" "java/lang/Object" consts calls).take 4 =
      [0xCA, 0xFE, 0xBA, 0xBE] := by
  rfl

#print axioms asmClassBytes_magic
theorem reifyCallsClass_magic (calls : List String) :
    (reifyCallsClassBytes calls).take 4 = [0xCA, 0xFE, 0xBA, 0xBE] := by
  rfl

theorem deftypeNilClass_magic (calls : List String) :
    (deftypeNilClassBytes calls).take 4 = [0xCA, 0xFE, 0xBA, 0xBE] := by
  rfl

#print axioms reifyCallsClass_magic
#print axioms deftypeNilClass_magic
theorem fnIdentityInvokeCode_exact : fnIdentityInvokeCode = [0x2B, 0xB0] := by
  rfl

theorem fnIdentityClass_magic :
    fnIdentityClassBytes.take 4 = [0xCA, 0xFE, 0xBA, 0xBE] := by
  rfl

theorem fnIdentityClass_length : fnIdentityClassBytes.length = 204 := by
  rfl

theorem cpUtf8_hi_header : (cpUtf8 "hi").take 3 = [1, 0, 2] := by
  rfl

#print axioms litOfExpr_nil
#print axioms litOfExpr_number
#print axioms litOfExpr_string
#print axioms classBytes_nil_magic
#print axioms classBytes_long_magic
#print axioms cpLong_big_high_word
#print axioms cpLong_42
#print axioms utf8Bytes_ascii
#print axioms utf8Bytes_nul_modified
#print axioms utf8Bytes_emoji_cesu8
#print axioms constFnClass_magic
#print axioms objExprClassBytesFromCalls_magic
#print axioms objExprClass_magic
#print axioms objExprClass_length
#print axioms fnMethodClassBytesNamed_magic
#print axioms codeFromAsmCalls_nilBody
#print axioms fnMethodClass_magic
#print axioms fnIdentityInvokeCode_exact
#print axioms fnIdentityClass_magic
#print axioms fnIdentityClass_length
#print axioms cpUtf8_hi_header

end Clj
