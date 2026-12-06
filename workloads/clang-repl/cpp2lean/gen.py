#!/usr/bin/env python3
"""cpp2lean's back end: the resolved form (ir/*.json, from tool/ir.cpp) to Lean.

    python3 gen.py ir/*.json --out lean/Gen

Writes, under the output directory:
- Fn.lean: one constructor per translated function (and `ext` for every other), `Fn.ofName`, and
  each polymorphic class's vtable;
- one file per C++ source with its functions' bodies, each a Lean definition that takes the
  dispatcher (`call`) and the fuel, so that no body is recursive;
- Run.lean: the dispatcher, recursive on fuel only;
- coverage.json: every function, its file and lines, translated or not and why.

Each body is the C++ function in the runtime's terms (Cpp/Rt.lean): an lvalue evaluates to an
address, a scalar prvalue to a value, an aggregate prvalue is evaluated into a destination; every
implicit conversion is the cast Clang wrote; destructors of locals and temporaries run where Clang
would run them.
"""
import json, os, re, sys


PATHS = [
    (re.compile(r'/[^\s:()]*?/include/c\+\+/\d+/'), 'libstdc++/'),
    (re.compile(r'/[^\s:()]*?/include/x86_64-linux-gnu/c\+\+/\d+/'), 'libstdc++/'),
    (re.compile(r'/[^\s:()]*?LLVM-23\.1\.0-Linux-X64/'), 'LLVM-23.1.0-Linux-X64/'),
    (re.compile(r'/[^\s:()]*?/llvm-project/'), 'llvm-project/'),
    (re.compile(r'/[^\s:()]*?/clang-src/llvm/'), 'llvm-project/'),
]


def clean(x):
    """A path or a name with the machine-specific part of each path replaced by what it is."""
    for r, t in PATHS:
        x = r.sub(t, x)
    return x


def lstr(x):
    """A Lean string literal."""
    out = []
    for ch in x:
        o = ord(ch)
        if ch == '\\':
            out.append('\\\\')
        elif ch == '"':
            out.append('\\"')
        elif ch == '\n':
            out.append('\\n')
        elif ch == '\t':
            out.append('\\t')
        elif ch == '\r':
            out.append('\\r')
        elif o < 0x20 or o == 0x7f:
            out.append('\\x%02x' % o)
        else:
            out.append(ch)
    return '"' + ''.join(out) + '"'

FUEL_NOTE = 'fuel'

# Header `static constexpr` globals whose values Clang does not put in an initializer expression
# (they are compile-time constants). Emitting them makes `global` initialization match C++.
CONST_INIT = {
    '_ZNSt17integral_constantIbLb1EE5valueE': 'store q .bool (Val.int 1)',
    '_ZNSt17integral_constantIbLb0EE5valueE': 'store q .bool (Val.int 0)',
    '_ZN4llvm9StringRef4nposE': 'store q (.int 8 false) (Val.int (-1))',
    '_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEE4nposE':
        'store q (.int 8 false) (Val.int (-1))',
}


class Gen:
    def __init__(self):
        self.fns = {}        # key -> function IR (with its file's type table)
        self.order = []
        self.records = {}    # qname -> record (first seen)
        self.vtables = {}    # class -> {method key -> callee key}
        self.globals = {}    # name -> global IR + types
        self.cover = []

    # ------------------------------------------------------------ loading
    def load(self, path):
        d = json.load(open(path))
        types = d['types']
        stem = os.path.basename(path)[:-5]
        for r, rec in d['records'].items():
            rec = dict(rec)
            rec['_types'] = types
            self.records.setdefault(r, rec)
            if 'vtable' in rec and rec['vtable']:
                self.vtables.setdefault(r, {k: v for k, v in rec['vtable'].items()})
        for g in d['globals']:
            g = dict(g)
            g['_types'] = types
            if g['name'] not in self.globals or (g.get('init') and not self.globals[g['name']].get('init')):
                self.globals[g['name']] = g
        for f in d['functions']:
            k = self.key(f)
            if k in self.fns:
                continue
            f = dict(f)
            for fld in ('sig', 'q', 'file', 'internal'):
                if isinstance(f.get(fld), str):
                    f[fld] = clean(f[fld])
            f['_types'] = types
            f['_tu'] = stem
            self.fns[k] = f
            self.order.append(k)

    @staticmethod
    def key(f):
        return (clean(f['internal']) + ':' if f.get('internal') else '') + f['name']

    # ------------------------------------------------------------ names
    def lname(self, k):
        f = self.fns[k]
        sig = f.get('sig', f['q'])
        if f.get('internal'):
            sig = os.path.basename(f['internal']) + ':' + sig
        if f.get('implicit'):
            sig += ' [implicit]'
        n = sig.replace('»', '>>').replace('«', '<<')
        return n

    def ident(self, k):
        return '«' + self.uniq[k] + '»'

    # ------------------------------------------------------------ types
    def tdesc(self, T, tid):
        return T.get(tid, {'k': 'other', 'size': -1, 'str': tid})

    def lty(self, T, tid):
        d = self.tdesc(T, tid)
        k = d['k']
        sz = d.get('size', -1)
        if k == 'int':
            return f'(.int {sz} {"true" if d.get("signed") else "false"})'
        if k == 'bool':
            return '.bool'
        if k in ('ptr', 'ref', 'nullptr'):
            return '.ptr'
        if k == 'memptr':
            return '.ptr'
        if k == 'float':
            return f'(.flt {sz})'
        if k == 'void':
            return '.void'
        return f'(.bytes {max(sz, 0)})'

    def size(self, T, tid):
        return max(self.tdesc(T, tid).get('size', 0), 0)

    def agg(self, T, tid):
        return self.tdesc(T, tid)['k'] in ('record', 'array')

    # ------------------------------------------------------------ callees
    def ckey(self, c):
        return (clean(c['internal']) + ':' if c.get('internal') else '') + c['name']

    def fnref(self, c):
        k = self.ckey(c)
        if c.get('kept') and k in self.fns:
            return 'Fn.' + self.ident(k)
        return f'(Fn.ext {json.dumps(c["name"])})'


class Body:
    """The Lean code of one function."""

    def __init__(self, g, f):
        self.g = g
        self.f = f
        self.T = f['_types']
        self.n = 0
        self.unsupported = []

    def fresh(self, p='t'):
        self.n += 1
        return f'{p}{self.n}'

    def ty(self, tid):
        return self.g.lty(self.T, tid)

    def size(self, tid):
        return self.g.size(self.T, tid)

    def agg(self, tid):
        return self.g.agg(self.T, tid)

    def desc(self, tid):
        return self.g.tdesc(self.T, tid)

    def empty_record(self, tid, seen=None):
        """An empty class, transitively: no fields and only empty bases. Assigning one is a
        no-op (C++ empty-base optimization means a one-byte copy would overwrite an enclosing
        object's first byte)."""
        seen = seen or set()
        if tid in seen:
            return True
        seen.add(tid)
        d = self.desc(tid)
        if d['k'] != 'record':
            return False
        rec = (self.g.records.get(d.get('rec', ''))
               or self.g.records.get(d.get('name', ''))
               or self.g.records.get(d.get('str', ''))
               or self.g.records.get(tid))
        if rec is None or rec.get('fields'):
            return False
        return all(self.empty_record(b['ty'], seen) for b in rec.get('bases', []))

    def lit(self, v):
        if isinstance(v, str):
            v = int(v)
        return f'({v} : Int)'

    def unsup(self, e, why=''):
        self.unsupported.append(f"{e.get('kind', e.get('e'))} {why}".strip())
        return f'(fault {json.dumps("unsupported: " + str(e.get("kind", e.get("e"))) + " " + why)} : M Val)'

    # ------------------------------------------------------------ scalar prvalues
    def ev(self, e):
        return self.asc(self._ev(e))

    def lv(self, e):
        return self.asc(self._lv(e))

    @staticmethod
    def asc(t):
        if t.startswith('(do ') and not t.endswith(': M Val)'):
            return '(' + t + ' : M Val)'
        return t

    def _ev(self, e):
        k = e.get('e')
        cat = e.get('cat', 'pr')
        if k in ('local', 'global', 'field', 'index', 'str', 'temp') or (cat != 'pr' and k not in ('call', 'cleanups', 'cast', 'cond', 'bin', 'un', 'fn')):
            # a glvalue where a value is expected: its address (Clang casts loads explicitly)
            return self.lv(e)
        if k == 'int':
            return f'(pure (Val.int {self.lit(e["v"])}) : M Val)'
        if k == 'bool':
            return f'(pure (Val.int {1 if e["v"] else 0}) : M Val)'
        if k == 'float':
            return f'(pure (Val.flt {float(e["v"])!r}) : M Val)'
        if k == 'null':
            return '(pure Val.null : M Val)'
        if k == 'zero':
            return '(pure Val.null : M Val)' if self.desc(e['ty'])['k'] in ('ptr', 'ref', 'nullptr') else '(pure (Val.int 0) : M Val)'
        if k == 'fn':
            return f'(pure (.fn {json.dumps(e["callee"]["name"])}) : M Val)'
        if k == 'this':
            return '(pure this : M Val)'
        if k == 'cast':
            return self.cast(e)
        if k == 'un':
            return self.un(e)
        if k == 'bin':
            return self.bin(e)
        if k == 'cond':
            return f'(do if (← truthy (← {self.ev(e["c"])})) then {self.ev(e["t"])} else {self.ev(e["f"])})'
        if k in ('call', 'icall'):
            return self.call(e, None)
        if k == 'cleanups':
            sub = e['sub']
            if sub.get('cat', 'pr') != 'pr':
                return f'(fullExpr dtor {self.lv(sub)})'
            if self.agg(sub['ty']):
                t = self.fresh()
                return f'(fullExpr dtor (do let {t} ← temp {self.size(sub["ty"])} false; {self.into(t, sub)}; pure {t}))'
            return f'(fullExpr dtor {self.ev(sub)})'
        if k == 'new':
            return self.new(e)
        if k == 'delete':
            return self.delete(e)
        if k == 'initlist' and not self.agg(e['ty']):
            # a scalar in braces: its one value, or zero
            if e.get('inits'):
                return self.ev(e['inits'][0])
            return self._ev({'e': 'zero', 'ty': e['ty']})
        if k in ('construct', 'bindtemp', 'initlist', 'lambda', 'stdinitlist'):
            # an aggregate prvalue whose value is discarded (or used as its address)
            t = self.fresh()
            return f'(do let {t} ← temp {self.size(e["ty"])} false; {self.into(t, e)}; pure {t})'
        if k == 'vaarg':
            # va_list keeps, in its first 8 bytes, the index in `args` of the next argument
            return (f'(do let ap ← {self.ev(e["ap"])}; let i ← (← load ap (.int 8 false)).toInt; '
                    f'store ap (.int 8 false) (Val.int (i + 1)); pure (arg args i.toNat))')
        if k == 'pseudoDtor':
            return f'(do let _ ← {self.evany(e["base"])}; pure Val.unit)'
        if k == 'atomic':
            return self.atomic(e)
        if k == 'unsupported':
            return self.unsup(e, e.get('why', ''))
        return self.unsup(e, 'in a value')

    def atomic(self, e):
        op = e['op']
        t = self.ty(e['elem'])
        p = self.ev(e['ptr'])
        vals = [self.ev(v) if v.get('cat', 'pr') == 'pr' else self.lv(v) for v in e.get('vals', [])]
        d = self.desc(e['elem'])
        wrap = (lambda x: f'(Val.int (wrap {d.get("size", 8)} {"true" if d.get("signed") else "false"} ({x})))') if d['k'] == 'int' else (lambda x: f'(Val.int ({x}))')
        if 'compare_exchange' in op:
            return (f'(do let p ← {p}; let ex ← {vals[0]}; let de ← {vals[1]}; let cur ← load p {t}; '
                    f'if (← valEq cur (← load ex {t})) then (do store p {t} de; pure (Val.int 1)) else (do store ex {t} cur; pure (Val.int 0)))')
        if op.endswith('load_n') or op.endswith('_load'):
            if op.endswith('_load') and not op.startswith('__c11') and len(vals) == 1:
                return f'(do let p ← {p}; let r ← {vals[0]}; store r {t} (← load p {t}); pure Val.unit)'
            return f'(do load (← {p}) {t})'
        if op.endswith('store_n') or op.endswith('_store'):
            v = vals[0]
            if op.endswith('_store') and not op.startswith('__c11'):
                v = f'(do load (← {vals[0]}) {t})'
            return f'(do store (← {p}) {t} (← {v}); pure Val.unit)'
        for name, fn in (('add', '+'), ('sub', '-')):
            if f'fetch_{name}' in op:
                return f'(do let p ← {p}; let old ← load p {t}; let v ← {vals[0]}; store p {t} {wrap(f"(← old.toInt) {fn} (← v.toInt)")}; pure old)'
            if f'{name}_fetch' in op:
                return f'(do let p ← {p}; let old ← load p {t}; let v ← {vals[0]}; let n := {wrap(f"(← old.toInt) {fn} (← v.toInt)")}; store p {t} n; pure n)'
        if 'exchange' in op:
            return f'(do let p ← {p}; let old ← load p {t}; store p {t} (← {vals[0]}); pure old)'
        return self.unsup(e, 'atomic ' + op)

    def cast(self, e):
        ck = e['kind']
        sub = e['sub']
        cat = e.get('cat', 'pr')
        if cat != 'pr':
            return self.lv(e)
        if ck == 'LValueToRValue':
            if self.agg(e['ty']):
                return self.lv(sub)
            return f'(do load (← {self.lv(sub)}) {self.ty(e["ty"])})'
        if ck in ('NoOp', 'BitCast', 'LValueBitCast', 'AddressSpaceConversion', 'ReinterpretMemberPointer',
                  'AtomicToNonAtomic', 'NonAtomicToAtomic', 'Dependent'):
            return self.ev(sub)
        if ck in ('ArrayToPointerDecay',):
            return self.lv(sub)
        if ck in ('FunctionToPointerDecay', 'BuiltinFnToFnPtr'):
            return self.ev(sub)
        if ck == 'IntegralCast':
            d = self.desc(e['ty'])
            return f'(do pure (Val.int (wrap {d["size"]} {"true" if d.get("signed") else "false"} (← (← {self.ev(sub)}).toInt))))'
        if ck in ('IntegralToBoolean', 'PointerToBoolean', 'FloatingToBoolean', 'MemberPointerToBoolean'):
            return f'(do pure (ofBool (← truthy (← {self.ev(sub)}))))'
        if ck == 'BooleanToSignedIntegral':
            return f'(do pure (Val.int (- (← (← {self.ev(sub)}).toInt))))'
        if ck in ('NullToPointer', 'NullToMemberPointer'):
            return f'(do let _ ← {self.ev(sub)}; pure Val.null)'
        if ck == 'IntegralToPointer':
            return f'(do pure (Val.ptr 0 (← (← {self.ev(sub)}).toInt)))'
        if ck == 'PointerToIntegral':
            d = self.desc(e['ty'])
            return f'(do pure (Val.int (wrap {d["size"]} {"true" if d.get("signed") else "false"} (← (← {self.ev(sub)}).toInt))))'
        if ck in ('DerivedToBase', 'UncheckedDerivedToBase', 'BaseToDerived'):
            off = e.get('off', 0)
            return f'(do let p ← {self.ev(sub)}; if (← truthy p) then ptrAdd p {self.lit(off)} else pure p)'
        if ck == 'ToVoid':
            return f'(do let _ ← {self.evany(sub)}; pure Val.unit)'
        if ck in ('UserDefinedConversion', 'ConstructorConversion'):
            if self.agg(e['ty']):
                t = self.fresh()
                return f'(do let {t} ← temp {self.size(e["ty"])} false; {self.into(t, sub)}; pure {t})'
            return self.ev(sub)
        if ck == 'IntegralToFloating':
            return f'(do pure (Val.flt (Float.ofInt (← (← {self.ev(sub)}).toInt))))'
        if ck == 'FloatingToIntegral':
            d = self.desc(e['ty'])
            return f'(do match ← {self.ev(sub)} with | .flt x => pure (Val.int (wrap {d["size"]} {"true" if d.get("signed") else "false"} (if x < 0 then - (Float.toUInt64 (-x)).toNat else (Float.toUInt64 x).toNat))) | v => pure v)'
        if ck in ('FloatingCast',):
            return self.ev(sub)
        return self.unsup(e, 'cast ' + ck)

    def evany(self, e):
        """Evaluate for effects, whatever its category."""
        if e.get('cat', 'pr') != 'pr':
            return self.lv(e)
        return self.ev(e)

    def isptr(self, tid):
        return self.desc(tid)['k'] in ('ptr', 'nullptr')

    def psize(self, tid):
        return max(self.desc(tid).get('psize', 1), 1)

    def un(self, e):
        op = e['op']
        sub = e['sub']
        if op == '&':
            return self.lv(sub)
        if op == '*':
            return self.lv(e)
        if op == '!':
            return f'(do pure (ofBool (!(← truthy (← {self.ev(sub)})))))'
        d = self.desc(e['ty'])
        if op in ('++', '--'):
            if e.get('cat', 'pr') != 'pr':
                return self.lv(e)
            # postfix: the old value
            t = self.fresh('p')
            step = self.incr(sub, t, op)
            return f'(do let {t} ← {self.lv(sub)}; let old ← load {t} {self.ty(sub["ty"])}; {step}; pure old)'
        if d['k'] == 'float':
            if op == '-':
                return f'(do match ← {self.ev(sub)} with | .flt x => pure (Val.flt (-x)) | v => pure v)'
            return self.ev(sub)
        sz, sg = d.get('size', 8), 'true' if d.get('signed') else 'false'
        if op == '-':
            return f'(do pure (Val.int (wrap {sz} {sg} (- (← (← {self.ev(sub)}).toInt)))))'
        if op == '+':
            return self.ev(sub)
        if op == '~':
            return f'(do pure (Val.int (wrap {sz} {sg} (-1 - (← (← {self.ev(sub)}).toInt)))))'
        if op in ('__extension__',):
            return self.ev(sub)
        return self.unsup(e, 'unary ' + op)

    def incr(self, sub, p, op):
        t = sub['ty']
        if self.isptr(t):
            n = self.psize(t) * (1 if op == '++' else -1)
            return f'store {p} .ptr (← ptrAdd (← load {p} .ptr) {self.lit(n)})'
        d = self.desc(t)
        if d['k'] == 'bool':
            return f'store {p} .bool (.int 1)'
        sz, sg = d.get('size', 8), 'true' if d.get('signed') else 'false'
        return f'store {p} {self.ty(t)} (.int (wrap {sz} {sg} ((← (← load {p} {self.ty(t)}).toInt) {"+" if op == "++" else "-"} 1)))'

    def arith(self, op, a, b, rty, lty, rrty):
        """`a op b` on values (Lean terms of type Val)."""
        d = self.desc(rty)
        if op in ('==', '!='):
            neg = '!' if op == '!=' else ''
            return f'(pure (ofBool ({neg}(← valEq {a} {b}))))'
        if op in ('<', '>', '<=', '>='):
            if self.isptr(lty) or self.isptr(rrty):
                return f'(do let (x, y) ← ptrCmp {a} {b}; pure (ofBool (x {op} y)))'
            if self.desc(lty)['k'] == 'float':
                return f'(do match {a}, {b} with | .flt x, .flt y => pure (ofBool (x {op} y)) | _, _ => fault "float compare")'
            return f'(do pure (ofBool ((← {a}.toInt) {op} (← {b}.toInt))))'
        if d['k'] == 'float':
            fop = {'+': '+', '-': '-', '*': '*', '/': '/'}.get(op)
            if not fop:
                return None
            return f'(do match {a}, {b} with | .flt x, .flt y => pure (Val.flt (x {fop} y)) | _, _ => fault "float arithmetic")'
        if self.isptr(lty) and op in ('+', '-') and not self.isptr(rrty):
            n = self.psize(lty)
            return f'(do ptrAdd {a} ({"" if op == "+" else "-"}(← {b}.toInt) * {n}))'
        if self.isptr(rrty) and op == '+':
            n = self.psize(rrty)
            return f'(do ptrAdd {b} ((← {a}.toInt) * {n}))'
        if self.isptr(lty) and self.isptr(rrty) and op == '-':
            n = self.psize(lty)
            return f'(do pure (Val.int (Int.tdiv (← ptrDiff {a} {b}) {n})))'
        sz, sg = d.get('size', 8), 'true' if d.get('signed') else 'false'
        x, y = f'(← {a}.toInt)', f'(← {b}.toInt)'
        ops = {'+': f'{x} + {y}', '-': f'{x} - {y}', '*': f'{x} * {y}',
               '&': f'band {x} {y}', '|': f'bor {x} {y}', '^': f'bxor {x} {y}',
               '<<': f'{x} * 2 ^ {y}.toNat', '>>': f'Int.fdiv {x} (2 ^ {y}.toNat)'}
        if op in ops:
            return f'(do pure (Val.int (wrap {sz} {sg} ({ops[op]}))))'
        if op in ('/', '%'):
            fn = 'Int.tdiv' if op == '/' else 'Int.tmod'
            return f'(do let y ← {b}.toInt; if y == 0 then fault "division by zero" else pure (Val.int (wrap {sz} {sg} ({fn} (← {a}.toInt) y))))'
        return None

    def bin(self, e):
        op = e['op']
        l, r = e['l'], e['r']
        if op == '&&':
            return f'(do if (← truthy (← {self.ev(l)})) then (do pure (ofBool (← truthy (← {self.ev(r)})))) else pure (Val.int 0))'
        if op == '||':
            return f'(do if (← truthy (← {self.ev(l)})) then pure (Val.int 1) else (do pure (ofBool (← truthy (← {self.ev(r)})))))'
        if op == ',':
            return f'(do let _ ← {self.evany(l)}; {self.ev(r) if r.get("cat","pr")=="pr" else self.lv(r)})'
        if op == '=' or (op.endswith('=') and op not in ('==', '!=', '<=', '>=')):
            if e.get('cat', 'pr') != 'pr':
                return self.lv(e)
            return f'(do let p ← {self.lv(e)}; load p {self.ty(e["ty"])})'
        x = self.arith(op, 'a', 'b', e['ty'], l['ty'], r['ty'])
        if x is None:
            return self.unsup(e, 'binary ' + op)
        return f'(do let a ← {self.ev(l)}; let b ← {self.ev(r)}; {x})'

    # ------------------------------------------------------------ glvalues
    def _lv(self, e):
        k = e.get('e')
        if k == 'local':
            return f'(pure {self.local(e["name"])} : M Val)'
        if k == 'global':
            gr = self.g.globals.get(e['name'])
            gid = self.g.gident.get(e['name'])
            if gid is not None:
                p = f'(gl_{gid} call fuel)'
            elif e['name'] in CONST_INIT:
                p = (f'(global {json.dumps(e["name"])} {self.size(e["ty"])} '
                     f'(fun q => do {CONST_INIT[e["name"]]}))')
            else:
                p = f'(global {json.dumps(e["name"])} {self.size(e["ty"])})'
            if e.get('ref'):
                return f'(do load (← {p}) .ptr)'
            return p
        if k == 'this':
            return '(pure this : M Val)'
        if k == 'field':
            base = self.ev(e['base']) if e.get('arrow') else self.lv(e['base'])
            a = f'(do ptrAdd (← {base}) {self.lit(e["off"])})'
            if e.get('ref'):
                return f'(do load (← {a}) .ptr)'
            return a
        if k == 'index':
            n = self.size(e['ty'])
            return f'(do ptrAdd (← {self.ev(e["base"])}) ((← (← {self.ev(e["idx"])}).toInt) * {n}))'
        if k == 'str':
            return f'(strLit {lstr(clean(e["v"]))})'
        if k == 'un':
            if e['op'] == '*':
                return self.ev(e['sub'])
            if e['op'] in ('++', '--'):
                t = self.fresh('p')
                return f'(do let {t} ← {self.lv(e["sub"])}; {self.incr(e["sub"], t, e["op"])}; pure {t})'
            if e['op'] == '__extension__':
                return self.lv(e['sub'])
        if k == 'temp':
            sub = e['sub']
            t = self.fresh()
            ext = 'true' if e.get('extended') else 'false'
            if self.agg(sub['ty']) or sub.get('cat', 'pr') == 'pr' and self.agg(e['ty']):
                return f'(do let {t} ← temp {self.size(e["ty"])} {ext}; {self.into(t, sub, extended=e.get("extended", False))}; pure {t})'
            if sub.get('cat', 'pr') != 'pr':
                return self.lv(sub)
            return f'(do let {t} ← temp {max(self.size(e["ty"]), 1)} {ext}; store {t} {self.ty(e["ty"])} (← {self.ev(sub)}); pure {t})'
        if k == 'cast':
            ck = e['kind']
            if ck in ('DerivedToBase', 'UncheckedDerivedToBase', 'BaseToDerived'):
                return f'(do ptrAdd (← {self.lv(e["sub"])}) {self.lit(e.get("off", 0))})'
            if ck in ('NoOp', 'LValueBitCast', 'BitCast', 'UserDefinedConversion', 'ConstructorConversion', 'Dependent'):
                return self.lv(e['sub']) if e['sub'].get('cat', 'pr') != 'pr' else self.ev(e['sub'])
            if ck == 'ToVoid':
                return self.ev(e)
            return self.ev(e['sub'])
        if k in ('call', 'icall'):
            return self.call(e, None)
        if k == 'cond':
            return f'(do if (← truthy (← {self.ev(e["c"])})) then {self.lv(e["t"])} else {self.lv(e["f"])})'
        if k == 'bin':
            op = e['op']
            l, r = e['l'], e['r']
            if op == ',':
                return f'(do let _ ← {self.evany(l)}; {self.lv(r)})'
            if op == '=':
                if self.agg(e['ty']):
                    if self.empty_record(e['ty']):
                        return f'(do let p ← {self.lv(l)}; pure p)'
                    return f'(do let p ← {self.lv(l)}; memcpy p (← {self.lv(r) if r.get("cat","pr")!="pr" else self.ev(r)}) {self.size(e["ty"])}; pure p)'
                return f'(do let v ← {self.ev(r)}; let p ← {self.lv(l)}; store p {self.ty(e["ty"])} v; pure p)'
            if op.endswith('='):
                bop = op[:-1]
                lt = l['ty']
                ct = e.get('compTy', lt)
                x = self.arith(bop, 'old', 'v', ct, lt, r['ty'])
                if x is None:
                    return self.unsup(e, 'compound ' + op)
                d = self.desc(lt)
                conv = ''
                if d['k'] == 'int':
                    conv = f'let n ← (do pure (Val.int (wrap {d["size"]} {"true" if d.get("signed") else "false"} (← n.toInt)))); '
                return f'(do let v ← {self.ev(r)}; let p ← {self.lv(l)}; let old ← load p {self.ty(lt)}; let n ← {x}; {conv}store p {self.ty(lt)} n; pure p)'
        if k == 'cleanups':
            return f'(fullExpr dtor {self.lv(e["sub"])})'
        if k == 'fn':
            return self._ev(e)
        if k in ('construct', 'bindtemp', 'initlist', 'lambda', 'stdinitlist', 'new'):
            return self.ev(e)
        if k == 'unsupported':
            return self.unsup(e, e.get('why', ''))
        return self.unsup(e, 'as an lvalue')

    def local(self, name):
        return 'l_' + re.sub(r'\W', '_', name)

    # ------------------------------------------------------------ aggregates into a destination
    def into(self, d, e, extended=False):
        k = e.get('e')
        if k == 'construct':
            c = e['callee']
            if e.get('trivialDefault'):
                return f'memset {d} 0 {self.size(e["ty"])}' if e.get('zero') else 'pure ()'
            if e.get('trivialCopy') and e['args']:
                if self.empty_record(e['ty']):
                    return 'pure ()'
                a = e['args'][0]
                src = self.lv(a) if a.get('cat', 'pr') != 'pr' else self.ev(a)
                return f'memcpy {d} (← {src}) {self.size(e["ty"])}'
            pre = f'memset {d} 0 {self.size(e["ty"])}; ' if e.get('zero') else ''
            return f'(do {pre}let _ ← call {self.g.fnref(c)} ([{d}] ++ {self.args(e["args"])}); pure ())'
        if k in ('call', 'icall'):
            return f'(do let _ ← {self.call(e, d)}; pure ())'
        if k == 'inheritedCtor':
            # the enclosing (inheriting) constructor's own arguments, passed on
            return f'(do let _ ← call {self.g.fnref(e["callee"])} ([{d}] ++ args.drop 1); pure ())'
        if k == 'bindtemp':
            inner = self.into(d, e['sub'], extended)
            if 'dtor' in e:
                # A named local (`l_*`) and the return object (`sret`) are not full-expression
                # temporaries: the local's scope cleanup destroys it, and the return object is
                # moved into the caller. Clang's cleanup list contains them here; emitting a
                # `pushTemp` would destroy them at the end of this expression (the unique_ptr
                # return and the line-editor optional were lost this way).
                if d.startswith('l_') or d == 'sret':
                    return inner
                push = 'pushCleanup' if extended else 'pushTemp'
                return f'(do {inner}; {push} {{ obj := {d}, dtor := some {json.dumps(self.g.dtorname(e["dtor"]))} }})'
            return inner
        if k == 'cast':
            ck = e['kind']
            if ck in ('NoOp', 'ConstructorConversion', 'UserDefinedConversion', 'DerivedToBase', 'UncheckedDerivedToBase', 'BitCast'):
                if e['sub'].get('cat', 'pr') == 'pr':
                    return self.into(d, e['sub'], extended)
                return f'memcpy {d} (← {self.lv(e["sub"])}) {self.size(e["ty"])}'
            if ck == 'LValueToRValue':
                return f'memcpy {d} (← {self.lv(e["sub"])}) {self.size(e["ty"])}'
        if k == 'cleanups':
            return f'(fullExpr dtor {self.into(d, e["sub"], extended)})'
        if k == 'cond':
            return f'(do if (← truthy (← {self.ev(e["c"])})) then {self.into(d, e["t"], extended)} else {self.into(d, e["f"], extended)})'
        if k == 'zero':
            return f'memset {d} 0 {self.size(e["ty"])}'
        if k == 'initlist':
            return self.initlist(d, e, extended)
        if k == 'lambda':
            parts = []
            for c in e.get('captures', []):
                if c.get('init') is None:
                    continue
                dst = f'(← ptrAdd {d} {self.lit(c.get("off", 0))})'
                cd = self.desc(c['ty'])
                if cd['k'] == 'ref':
                    parts.append(f'store {dst} .ptr (← {self.lv(c["init"])})')
                elif cd['k'] in ('record', 'array'):
                    t = self.fresh('c')
                    parts.append(f'let {t} ← ptrAdd {d} {self.lit(c.get("off", 0))}; {self.into(t, c["init"], extended)}')
                else:
                    parts.append(f'store {dst} {self.g.lty(self.T, c["ty"])} (← {self.ev(c["init"])})')
            if not parts:
                return 'pure ()'
            return '(do ' + '; '.join(parts) + ')'
        if k == 'str':
            n = self.size(e['ty'])
            return f'memcpy {d} (← strLit {lstr(clean(e["v"]))}) {n}'
        if k == 'stdinitlist':
            sub = e['sub']
            n = self.desc(sub['ty']).get('n', 0)
            return f'(do let arr ← {self.lv(sub)}; store {d} .ptr arr; store (← ptrAdd {d} 8) (.int 8 false) (.int {n}))'
        if k == 'temp':
            return f'memcpy {d} (← {self.lv(e)}) {self.size(e["ty"])}'
        if e.get('cat', 'pr') != 'pr':
            return f'memcpy {d} (← {self.lv(e)}) {self.size(e["ty"])}'
        if k == 'unsupported':
            return f'(do let _ ← {self.unsup(e, e.get("why", ""))}; pure ())'
        return f'(do let _ ← {self.unsup(e, "as an aggregate")}; pure ())'

    def initlist(self, d, e, extended):
        parts = []
        dt = self.desc(e['ty'])
        inits = e.get('inits', [])
        if dt['k'] == 'array':
            esz = self.size(dt['elem'])
            for i, x in enumerate(inits):
                parts.append(self.place(f'(← ptrAdd {d} {i * esz})', x, extended))
        else:
            rec = self.g.records.get(e.get('rec', ''))
            if rec is None and not inits:
                return f'memset {d} 0 {self.size(e["ty"])}'
            if rec is None:
                return f'(do let _ ← {self.unsup(e, "init list of an unknown record")}; pure ())'
            fields = rec['fields']
            bases = rec.get('bases', [])
            targets = [(b['off'], b['ty'], rec['_types']) for b in bases] + [(f['off'], f['ty'], rec['_types']) for f in fields]
            if e.get('unionField'):
                targets = [(f['off'], f['ty'], rec['_types']) for f in fields if f['name'] == e['unionField']]
            for (off, _, _), x in zip(targets, inits):
                parts.append(self.place(f'(← ptrAdd {d} {off})', x, extended))
        if not parts:
            return 'pure ()'
        return '(do ' + '; '.join(parts) + ')'

    def place(self, dst, x, extended):
        if self.agg(x['ty']) and x.get('cat', 'pr') == 'pr':
            t = self.fresh('f')
            return f'let {t} ← (pure {dst} : M Val); {self.into(t, x, extended)}'.replace(f'(pure {dst} : M Val)', dst[3:-1] if dst.startswith('(← ') else dst)
        if self.desc(x['ty'])['k'] == 'ref' or (x.get('cat', 'pr') != 'pr' and not self.agg(x['ty'])):
            return f'store {dst} .ptr (← {self.lv(x)})'
        return f'store {dst} {self.ty(x["ty"])} (← {self.ev(x)})'

    # ------------------------------------------------------------ calls
    def args(self, args):
        out = []
        for a in args:
            if a.get('cat', 'pr') != 'pr':
                out.append(f'(← {self.lv(a)})')
            elif self.agg(a['ty']):
                t = self.fresh('a')
                out.append(f'(← (do let {t} ← temp {self.size(a["ty"])} false; {self.into(t, a)}; pure {t}))')
            else:
                out.append(f'(← {self.ev(a)})')
        return '[' + ', '.join(out) + ']'

    IDENTITY = ('std::move', 'std::forward', 'std::move_if_noexcept', 'std::as_const', 'std::forward_like',
                'std::addressof', 'std::__addressof')

    def call(self, e, dest):
        c = e.get('callee', {})
        if c.get('q') in ('__builtin_va_start', '__builtin_c23_va_start') and e.get('args'):
            first = (1 if 'this' in self.f else 0) + len(self.f.get('params', []))
            return f'(do store (← {self.ev(e["args"][0])}) (.int 8 false) (Val.int {first}); pure Val.unit)'
        if c.get('q') in ('__builtin_va_end',):
            return '(pure Val.unit : M Val)'
        if not c.get('kept') and c.get('q') in self.IDENTITY and len(e.get('args', [])) == 1:
            # Clang's builtins for these: the argument's address, no call
            a = e['args'][0]
            return self.lv(a) if a.get('cat', 'pr') != 'pr' else self.ev(a)
        lead = []
        if 'obj' in e:
            o = e['obj']
            obj = self.ev(o) if (e.get('arrow') or o.get('cat', 'pr') == 'pr' and not self.agg(o['ty'])) else self.lv(o)
            if o.get('cat', 'pr') == 'pr' and self.agg(o['ty']):
                t = self.fresh('o')
                obj = f'(do let {t} ← temp {self.size(o["ty"])} false; {self.into(t, o)}; pure {t})'
            lead.append(f'(← {obj})')
        rt = c.get('ret') if c else None
        sret = None
        if e.get('e') == 'call' and rt and self.agg(rt):
            if dest is None:
                sret = self.fresh('r')
            lead.append(dest if dest else sret)
        args = self.args(e.get('args', []))
        al = '([' + ', '.join(lead) + '] ++ ' + args + ')' if lead else args
        if e.get('e') == 'icall':
            fp = self.ev(e['fnptr'])
            inner = f'(do callPtr call (← {fp}) {al})'
        elif c.get('trivial') and e.get('op') == '=' and 'obj' in e and e.get('args'):
            if self.empty_record(e['ty']):
                return f'(do let p ← {self.lv(e["obj"])}; pure p)'
            a = e['args'][0]
            src = self.lv(a) if a.get('cat', 'pr') != 'pr' else self.ev(a)
            n = self.size(e['ty'])
            return f'(do let p ← {self.lv(e["obj"])}; memcpy p (← {src}) {n}; pure p)'
        elif c.get('virtual') and not e.get('qualified') and 'obj' in e:
            inner = f'(do vcall call {json.dumps(c["name"])} {al})'
        else:
            inner = f'(do call {self.g.fnref(c)} {al})'
        if sret:
            return f'(do let {sret} ← temp {self.size(rt)} false; let _ ← {inner}; pure {sret})'
        return inner

    def new(self, e):
        alloc_sz = self.size(e['alloc'])
        if e.get('reserved') and e.get('placement'):
            p = f'(← {self.ev(e["placement"][0])})'
        elif e.get('array'):
            p = f'(← (do let n ← (← {self.ev(e["count"])}).toInt; newBlock (n.toNat * {alloc_sz}) "new[]"))'
        else:
            p = f'(← newBlock {alloc_sz} "new")'
        if 'init' not in e:
            return f'(do let q := {p}; pure q)'
        init = e['init']
        if self.agg(e['alloc']):
            return f'(do let q := {p}; {self.into("q", init)}; pure q)'
        if e.get('array'):
            return f'(do let q := {p}; pure q)'
        return f'(do let q := {p}; store q {self.ty(e["alloc"])} (← {self.ev(init)}); pure q)'

    def delete(self, e):
        a = self.ev(e['arg'])
        dt = ''
        if 'dtor' in e and not e.get('array'):
            c = e['dtor']
            callit = f'vcall call {json.dumps(c["name"])} [q]' if c.get('virtual') else f'call {self.g.fnref(c)} [q]'
            dt = f'(if (← truthy q) then (do let _ ← {callit}; pure ()) else pure ()); '
        return f'(do let q ← {a}; {dt}deleteBlock q; pure Val.unit)'

    # ------------------------------------------------------------ statements
    def stmts(self, s, ind):
        """Lines of a do-block for statement s."""
        k = s.get('s')
        p = ' ' * ind
        if k == 'block':
            if s.get('noscope'):
                inner = []
                for x in s.get('body', []):
                    inner += self.stmts(x, ind)
                return inner or [p + 'pure ()']
            inner = []
            for x in s.get('body', []):
                inner += self.stmts(x, ind + 2)
            if not inner:
                inner = [' ' * (ind + 2) + 'pure ()']
            return [p + 'scope dtor (do'] + inner + [p + '  pure ())']
        if k == 'decls':
            out = []
            for v in s.get('decls', []):
                out += self.var(v, ind)
            return out
        if k == 'expr':
            e = s['e']
            return [p + f'let _ ← {self.evany(e)}']
        if k == 'return':
            if 'value' not in s:
                return [p + 'throw (.ret .unit)']
            v = s['value']
            rt = self.f.get('ret')
            if rt and self.agg(rt) and v.get('cat', 'pr') == 'pr':
                return [p + f'{self.into("sret", v)}', p + 'throw (.ret sret)']
            if rt and self.desc(rt)['k'] == 'ref':
                return [p + f'throw (.ret (← {self.lv(v)}))']
            return [p + f'throw (.ret (← {self.evany(v)}))']
        if k == 'if':
            out = [p + 'scope dtor (do']
            q = ind + 2
            if 'init' in s:
                out += self.stmts(s['init'], q)
            if 'condvar' in s:
                out += self.var(s['condvar'], q)
            out.append(' ' * q + f'if (← truthy (← {self.ev(s["cond"])})) then')
            out += self.branch(s['then'], q + 2)
            out.append(' ' * q + 'else')
            if 'else' in s:
                out += self.branch(s['else'], q + 2)
            else:
                out.append(' ' * (q + 2) + 'pure ()')
            out.append(p + '  pure ())')
            return out
        if k in ('while', 'for', 'do'):
            out = [p + 'scope dtor (do']
            q = ind + 2
            if 'init' in s:
                out += self.stmts(s['init'], q)
            cond = '(pure true)'
            inc = f'(do let _ ← {self.evany(s["inc"])}; pure ())' if 'inc' in s else '(pure ())'
            if 'condvar' in s:
                # the variable is made anew each iteration, in scope in the body, destroyed after it
                out.append(' ' * q + f'loop fuel {cond}')
                out.append(' ' * (q + 2) + '(scope dtor (do')
                out += self.var(s['condvar'], q + 4)
                out.append(' ' * (q + 4) + f'if !(← truthy (← {self.ev(s["cond"])})) then throw .brk')
                out += self.branch(s['body'], q + 4)
                out.append(' ' * (q + 4) + 'pure ()))')
                out.append(' ' * (q + 2) + f'{inc} (doFirst := false)')
                out.append(p + '  pure ())')
                return out
            elif 'cond' in s:
                cond = f'(do truthy (← {self.ev(s["cond"])}))'
            body = self.branch(s['body'], q + 2)
            out.append(' ' * q + f'loop fuel {cond}')
            out += body
            out.append(' ' * (q + 2) + f'{inc} (doFirst := {"true" if k == "do" else "false"})')
            out.append(p + '  pure ())')
            return out
        if k == 'switch':
            out = [p + 'scope dtor (do']
            q = ind + 2
            if 'init' in s:
                out += self.stmts(s['init'], q)
            if 'condvar' in s:
                out += self.var(s['condvar'], q)
            arms = self.arms(s['body'])
            out.append(' ' * q + f'switch (← (← {self.ev(s["cond"])}).toInt) [')
            for i, (labels, isdef, body) in enumerate(arms):
                ls = '[' + ', '.join(self.lit(x) for x in labels) + ']'
                out.append(' ' * (q + 2) + f'({ls}, {"true" if isdef else "false"}, (do')
                inner = []
                for x in body:
                    inner += self.stmts(x, q + 6)
                out += inner if inner else [' ' * (q + 6) + 'pure ()']
                out.append(' ' * (q + 6) + 'pure ()))' + (',' if i + 1 < len(arms) else ''))
            out.append(' ' * q + ']')
            out.append(p + '  pure ())')
            return out
        if k == 'break':
            return [p + 'throw .brk']
        if k == 'continue':
            return [p + 'throw .cont']
        if k == 'skip':
            return [p + 'pure ()']
        if k in ('case', 'default'):
            # a label outside a switch's top level
            self.unsupported.append('case label nested in a switch')
            return [p + 'fault "unsupported: nested case label"']
        self.unsupported.append('statement ' + str(s.get('kind', k)))
        return [p + f'fault {json.dumps("unsupported statement: " + str(s.get("kind", k)))}']

    def branch(self, s, ind):
        lines = self.stmts(s, ind + 2)
        return [' ' * ind + '(do'] + lines + [' ' * (ind + 2) + 'pure ())']

    def arms(self, body):
        """A switch body's statements grouped by the labels before them."""
        items = body.get('body', []) if body.get('s') == 'block' else [body]
        arms = []
        cur = None
        for x in items:
            labels, isdef = [], False
            while x.get('s') in ('case', 'default'):
                if x['s'] == 'case':
                    labels.append(x.get('v', 0))
                else:
                    isdef = True
                x = x['sub']
            if labels or isdef or cur is None:
                cur = [labels, isdef, []]
                arms.append(cur)
            cur[2].append(x)
        return [tuple(a) for a in arms]

    def var(self, v, ind):
        p = ' ' * ind
        name = self.local(v['name'])
        out = []
        if v.get('ref'):
            if 'init' in v:
                init = v['init']
                out.append(p + f'let {name} ← {self.lv(init) if init.get("cat","pr")!="pr" else self.ev(init)}')
            else:
                out.append(p + f'let {name} := Val.null')
            for b in v.get('bindings', []):
                if 'holding' in b:
                    out += self.var(b['holding'], ind)
            return out
        if v.get('static'):
            size = self.size(v['ty'])
            key = self.g.fkey(self.f) + '::' + v['name']
            init = ''
            if 'init' in v:
                init = f' (fun q => do {self.initinto("q", v)})'
            out.append(p + f'let {name} ← global {json.dumps(key)} {size}{init}')
            return out
        size = self.size(v['ty'])
        out.append(p + f'let {name} ← «local» {max(size, 1)} {json.dumps(v["name"])}')
        if 'init' in v:
            out.append(p + self.initinto(name, v))
        if 'dtor' in v:
            out.append(p + f'pushCleanup {{ obj := {name}, dtor := some {json.dumps(self.g.dtorname(v["dtor"]))} }}')
        for b in v.get('bindings', []):
            if 'holding' in b:
                out += self.var(b['holding'], ind)
        return out

    def initinto(self, name, v):
        init = v['init']
        if self.agg(v['ty']):
            if init.get('cat', 'pr') != 'pr':
                return f'memcpy {name} (← {self.lv(init)}) {self.size(v["ty"])}'
            return self.into(name, init)
        if init.get('e') == 'cleanups' and init['sub'].get('cat', 'pr') != 'pr':
            return f'store {name} {self.ty(v["ty"])} (← fullExpr dtor (do load (← {self.lv(init["sub"])}) {self.ty(v["ty"])}))'
        return f'store {name} {self.ty(v["ty"])} (← {self.ev(init)})'

    # ------------------------------------------------------------ the function
    def function(self):
        f = self.f
        lines = []
        i = 0
        binds = []
        if 'this' in f:
            binds.append(f'  let this := arg args {i}')
            i += 1
        else:
            binds.append('  let this := Val.null')
        rt = f.get('ret')
        if rt and self.agg(rt):
            binds.append(f'  let sret := arg args {i}')
            i += 1
        else:
            binds.append('  let sret := Val.null')
        pre = []
        for prm in f.get('params', []):
            nm = self.local(prm['name'])
            if prm.get('ref') or self.agg(prm['ty']):
                binds.append(f'  let {nm} := arg args {i}')
            else:
                pre.append(f'    let {nm} ← param (arg args {i}) {self.ty(prm["ty"])} {json.dumps(prm["name"])}')
            i += 1
        body = []
        kind = f.get('kind')
        if kind == 'ctor':
            inits = f.get('inits', [])
            bases = [x for x in inits if 'base' in x or x.get('delegating')]
            members = [x for x in inits if 'field' in x]
            for x in bases:
                body += self.ctorinit(x, 4)
            if f.get('vptr'):
                body.append(f'    store this .ptr (.vt {json.dumps(f["vptr"])})')
            for x in members:
                body += self.ctorinit(x, 4)
        if kind == 'dtor' and f.get('vptr'):
            body.append(f'    store this .ptr (.vt {json.dumps(f["vptr"])})')
        if f.get('body'):
            body += self.stmts(f['body'], 4)
        if kind == 'dtor':
            for a in f.get('after', []):
                body.append(f'    let _ ← call {self.g.fnref(a["dtor"])} [(← ptrAdd this {self.lit(a["off"])})]')
        if not body and not pre:
            body = ['    pure ()']
        name = self.g.ident(self.g.fkey(f))
        doc = f"/-- `{f['sig']}`, {f['file']}:{f['line']}-{f['end']}. -/".replace('-/` ', '- /`')
        lines.append(doc)
        lines.append(f'def {name} (call : Fn → List Val → M Val) (fuel : Nat) (args : List Val) : M Val := do')
        lines += binds
        lines.append('  let dtor := fun (d : String) (p : Val) => do let _ ← call (Fn.ofName d) [p]; pure ()')
        lines.append('  let _ := this_unused this sret dtor fuel')
        lines.append('  Cpp.body <| scope dtor (do')
        lines += pre
        lines += body
        lines.append('    pure ())')
        return lines

    def ctorinit(self, x, ind):
        p = ' ' * ind
        if x.get('unsupported') or 'init' not in x:
            return []
        dst = f'(← ptrAdd this {self.lit(x["off"])})'
        init = x['init']
        if x.get('ref'):
            return [p + f'store {dst} .ptr (← {self.lv(init) if init.get("cat","pr")!="pr" else self.ev(init)})']
        if self.agg(x['ty']):
            t = self.fresh('m')
            if init.get('cat', 'pr') != 'pr':
                return [p + f'memcpy {dst} (← {self.lv(init)}) {self.size(x["ty"])}']
            return [p + f'let {t} ← ptrAdd this {self.lit(x["off"])}', p + self.into(t, init)]
        if 'bits' in x:
            return [p + f'storeBits {dst} {x.get("bitoff", 0)} {x["bits"]} (← {self.ev(init)})']
        return [p + f'store {dst} {self.ty(x["ty"])} (← {self.ev(init)})']


def main():
    args = sys.argv[1:]
    out = 'lean/Gen'
    ns = 'Gen'
    if '--out' in args:
        i = args.index('--out')
        out = args[i + 1]
        args = args[:i] + args[i + 2:]
    if '--namespace' in args:
        i = args.index('--namespace')
        ns = args[i + 1]
        args = args[:i] + args[i + 2:]
    g = Gen()
    for p in args:
        g.load(p)
    # unique Lean names
    g.uniq = {}
    seen = {}
    for k in g.order:
        n = g.lname(k)
        if n in seen:
            seen[n] += 1
            n = f'{n} #{seen[n]}'
        else:
            seen[n] = 1
        g.uniq[k] = n
    g.fkey = Gen.key
    g.dtorname = lambda c: c['name'] if not c.get('internal') else clean(c['internal']) + ':' + c['name']
    # globals with an initializer written in the kept files
    g.gident = {}
    for i, (name, gl) in enumerate(sorted(g.globals.items())):
        if gl.get('kept') or gl.get('init') or name in CONST_INIT:
            g.gident[name] = i
    os.makedirs(out, exist_ok=True)
    # A previous run's files are stale: a translation unit can split differently (or disappear)
    # when the headers or the translator change. Start from a clean generated directory.
    for name in os.listdir(out):
        if re.fullmatch(r'(U_.*\.lean|Fn\.lean|Run\.lean|Globals\.lean|coverage\.json)', name):
            os.remove(os.path.join(out, name))
    mod = os.path.basename(out.rstrip('/'))
    # ---- Fn.lean
    fl = ['import Cpp.Rt', '', '/-! Generated by cpp2lean from the resolved form of the translated files. -/', '',
          f'namespace {ns}', 'open Cpp', '']
    CH = 200
    chunks = [g.order[i:i + CH] for i in range(0, len(g.order), CH)]
    g.chunk = {}
    for ci, ch in enumerate(chunks):
        fl.append(f'/-- Translated functions, part {ci + 1}. -/')
        fl.append(f'inductive F{ci} where')
        for k in ch:
            fl.append(f'  | {g.ident(k)}')
            g.chunk[k] = ci
        fl.append('  deriving Repr, Inhabited')
        fl.append('')
    fl.append('/-- Every translated function, and `ext` for any other. -/')
    fl.append('inductive Fn where')
    for ci in range(len(chunks)):
        fl.append(f'  | c{ci} (f : F{ci})')
    fl.append('  | ext (name : String)')
    fl.append('  deriving Repr, Inhabited')
    fl.append('')
    for k in g.order:
        fl.append(f'@[match_pattern] abbrev Fn.{g.ident(k)} : Fn := .c{g.chunk[k]} .{g.ident(k)}')
    fl.append('')
    # by name, in buckets by the name's length (one match per bucket stays small)
    NB = 97
    buckets = {}
    for k in g.order:
        buckets.setdefault(len(k) % NB, []).append(k)
    for bi in sorted(buckets):
        fl.append(f'def Fn.ofName{bi} : String → Fn')
        for k in buckets[bi]:
            fl.append(f'  | {json.dumps(k)} => Fn.{g.ident(k)}')
        fl.append('  | s => .ext s')
        fl.append('')
    fl.append('/-- A function by its mangled name (internal ones prefixed with their file). -/')
    fl.append('def Fn.ofName (s : String) : Fn :=')
    fl.append(f'  match s.length % {NB} with')
    for bi in sorted(buckets):
        fl.append(f'  | {bi} => Fn.ofName{bi} s')
    fl.append('  | _ => .ext s')
    fl.append('')
    fl.append('/-- Each polymorphic class\'s final overriders: (class, method) to the function to call. -/')
    fl.append('def vtable : String → String → Option Fn')
    for cls, vt in sorted(g.vtables.items()):
        for m, c in sorted(vt.items()):
            ck = g.ckey(c)
            if c.get('kept') and ck in g.fns:
                fl.append(f'  | {json.dumps(cls)}, {json.dumps(m)} => some Fn.{g.ident(ck)}')
    fl.append('  | _, _ => none')
    fl.append('')
    fl.append('/-- A virtual call: the overrider of the object\'s dynamic class, else the external function. -/')
    fl.append('def vcall (call : Fn → List Val → M Val) (m : String) (args : List Val) : M Val := do')
    fl.append('  match ← tryCatch (load (arg args 0) .ptr) (fun _ => pure Val.undef) with')
    fl.append('  | .vt cls => match vtable cls m with')
    fl.append('    | some f => call f args')
    fl.append('    | none => call (.ext m) args')
    fl.append('  | _ => call (.ext m) args')
    fl.append('')
    fl.append('def callPtr (call : Fn → List Val → M Val) (f : Val) (args : List Val) : M Val :=')
    fl.append('  match f with')
    fl.append('  | .fn n => call (Fn.ofName n) args')
    fl.append('  -- a trivial destructor has no function; the front end passes `unit` for it')
    fl.append('  | .unit => pure .unit')
    fl.append('  | v => fault s!"call through {repr v}"')
    fl.append('')
    fl.append('def newBlock (n : Nat) (what : String) : M Val := alloc n what')
    fl.append('def deleteBlock (p : Val) : M Unit := free p')
    fl.append('def this_unused (_ _ : Val) (_ : String → Val → M Unit) (_ : Nat) : Unit := ()')
    fl.append('def storeBits (p : Val) (bitoff bits : Nat) (v : Val) : M Unit := do')
    fl.append('  let n := (bitoff + bits + 7) / 8')
    fl.append('  -- a bitfield store may be the first write to a byte; an undef byte is zero bits')
    fl.append('  let old ← match ← load p (.int n false) with')
    fl.append('    | .int k => pure k')
    fl.append('    | .undef => pure 0')
    fl.append('    | x => x.toInt')
    fl.append('  let m : Int := ((2 : Int) ^ bits - 1) * 2 ^ bitoff')
    fl.append('  let x := bor (band old (-1 - m)) (band ((← v.toInt) * 2 ^ bitoff) m)')
    fl.append('  store p (.int n false) (.int x)')
    fl.append('')
    fl.append(f'end {ns}')
    open(os.path.join(out, 'Fn.lean'), 'w').write('\n'.join(fl) + '\n')
    # ---- bodies, one file per translation unit
    tus = {}
    for k in g.order:
        tus.setdefault(g.fns[k]['_tu'], []).append(k)
    cover = []
    files = []
    parts = []
    for tu, ks in tus.items():
        for j in range(0, len(ks), 120):
            parts.append((tu if j == 0 else f'{tu}_{j // 120}', tu, ks[j:j + 120]))
    for part, tu, ks in parts:
        L = [f'import {mod}.Globals', '', f'/-! Generated by cpp2lean: functions first met in `{tu}.cpp`. -/', '',
             'set_option maxRecDepth 4000', 'set_option maxHeartbeats 4000000', '',
             f'namespace {ns}', 'open Cpp', '']
        for k in ks:
            f = g.fns[k]
            b = Body(g, f)
            try:
                L += b.function()
            except Exception as ex:  # a construct the generator does not know
                b.unsupported.append('generator: ' + repr(ex))
                L.append(f'def {g.ident(k)} (call : Fn → List Val → M Val) (fuel : Nat) (args : List Val) : M Val :=')
                L.append(f'  fault {json.dumps("not translated: " + repr(ex))}')
            L.append('')
            cover.append({'fn': g.uniq[k], 'file': f['file'], 'line': f['line'], 'end': f['end'],
                          'implicit': f.get('implicit', False), 'unsupported': b.unsupported, 'tu': tu})
        L.append(f'end {ns}')
        fn = 'U_' + re.sub(r'\W', '_', part)
        open(os.path.join(out, fn + '.lean'), 'w').write('\n'.join(L) + '\n')
        files.append(fn)
    # ---- globals
    GL = [f'import {mod}.Fn', '', '/-! Generated by cpp2lean: the globals written in the translated files. -/', '',
          f'namespace {ns}', 'open Cpp', '']
    for name, gid in sorted(g.gident.items(), key=lambda x: x[1]):
        gl = g.globals[name]
        T = gl['_types']
        size = g.size(T, gl['ty'])
        init = ''
        if gl.get('init'):
            fake = {'_types': T, 'sig': gl['q'], 'file': '', 'line': 0, 'end': 0, 'name': name}
            b = Body(g, fake)
            init = ' (fun q => do ' + b.initinto('q', {'ty': gl['ty'], 'init': gl['init']}) + ')'
        elif name in CONST_INIT:
            init = ' (fun q => do ' + CONST_INIT[name] + ')'
        GL.append(f'/-- `{gl["q"]}`. -/')
        GL.append(f'def gl_{gid} (call : Fn → List Val → M Val) (fuel : Nat) : M Val := do')
        GL.append('  let dtor := fun (d : String) (p : Val) => do let _ ← call (Fn.ofName d) [p]; pure ()')
        GL.append('  let this := Val.null')
        GL.append('  let _ := this_unused this this dtor fuel')
        GL.append(f'  global {json.dumps(name)} {size}{init}')
        GL.append('')
    GL.append(f'end {ns}')
    open(os.path.join(out, 'Globals.lean'), 'w').write('\n'.join(GL) + '\n')
    # ---- the dispatcher
    R = [f'import {mod}.{f}' for f in files] + ['', '/-! Generated by cpp2lean: the dispatcher. -/', '',
         f'namespace {ns}', 'open Cpp', '',
         '/-- Calls a function: a translated one runs its body with one less fuel; any other goes to',
         'the external models, which may call back by mangled name. -/',
         'def run (ext : (String → List Val → M Val) → String → List Val → M Val) : Nat → Fn → List Val → M Val',
         '  | 0, _, _ => throw .fuel',
         '  | n + 1, f, args =>',
         '    let call := run ext n',
         '    match f with']
    for ci in sorted(set(g.chunk.values())):
        R.append(f'    | .c{ci} g => match g with')
        for k in g.order:
            if g.chunk[k] == ci:
                R.append(f'      | .{g.ident(k)} => {g.ident(k)} call n args')
    R.append('    | .ext s => ext (fun m a => call (Fn.ofName m) a) s args')
    R.append('')
    R.append(f'end {ns}')
    open(os.path.join(out, 'Run.lean'), 'w').write('\n'.join(R) + '\n')
    json.dump(cover, open(os.path.join(out, 'coverage.json'), 'w'), indent=1)
    n_uns = sum(1 for c in cover if c['unsupported'])
    print(f'{len(g.order)} functions, {n_uns} with an unsupported construct; files: {", ".join(files)}')


if __name__ == '__main__':
    main()
