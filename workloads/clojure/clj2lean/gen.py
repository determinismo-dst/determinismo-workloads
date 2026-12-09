#!/usr/bin/env python3
"""clj2lean's back end: the analyzed Clojure (tool/Analyze.java -> JSON) to Lean.

    python3 gen.py --ir total.json --out lean --cases tests/cases.edn

Writes `lean/Gen.lean` (one non-recursive definition per Clojure fn, the generated dispatcher,
and the def-name table) and `lean/Main.lean` (the differential cases). It also writes
`lean/coverage.json`: every top-level def, its source line, its generated id, and every call it
leaves external.

The rules are deliberately small and explicit. A form the back end does not know is an error,
not a guess; an interop call it does not model is `Clj.external`, which stops that run with the
call named. The next slice adds rules; nothing silently falls back.
"""
import argparse
import json
import os
import re
import sys

# ---------------------------------------------------------------- kernel tables

# Var in value position -> kernel function id (must match Clj/Rt.lean).
CORE_VALUES = {
    "clojure.core/+": 0,
    "clojure.core/-": 1,
    "clojure.core/*": 2,
    "clojure.core/inc": 3,
    "clojure.core/dec": 4,
    "clojure.core/<": 5,
    "clojure.core/>": 6,
    "clojure.core/<=": 7,
    "clojure.core/>=": 8,
    "clojure.core/=": 9,
    "clojure.core/count": 10,
    "clojure.core/first": 11,
    "clojure.core/rest": 12,
    "clojure.core/next": 13,
    "clojure.core/second": 14,
    "clojure.core/conj": 15,
    # transients are persistent values here: conj! is conj
    "clojure.core/conj!": 15,
    "clojure.core/nth": 16,
    "clojure.core/reduce": 17,
    "clojure.core/map": 18,
    "clojure.core/filter": 19,
    "clojure.core/seq": 20,
    "clojure.core/cons": 21,
    "clojure.core/vector": 22,
    "clojure.core/list": 23,
    "clojure.core/every?": 24,
    "clojure.core/contains?": 25,
    "clojure.core/disj": 26,
    "clojure.core/set": 27,
    "clojure.core/get": 28,
    "clojure.core/assoc": 29,
    "clojure.core/dissoc": 30,
    "clojure.core/keys": 31,
    "clojure.core/vals": 32,
    "clojure.core/merge": 33,
    "clojure.core/select-keys": 34,
    "clojure.core/apply": 35,
    "clojure.core/reduce-kv": 36,
    "clojure.core/transient": 37,
    "clojure.core/persistent!": 38,
    "clojure.core/assoc!": 39,
    "clojure.core/atom": 40,
    "clojure.core/deref": 41,
    "clojure.core/swap!": 42,
    "clojure.core/reset!": 43,
    "clojure.core/compare-and-set!": 44,
    "clojure.core/future-call": 45,
    "clojure.core/promise": 46,
    "clojure.core/deliver": 47,
    "clojure.core/ref": 48,
    "clojure.core/alter": 49,
    "clojure.core/commute": 50,
    "clojure.core/ensure": 51,
    "clojure.core/ref-set": 52,
    "clojure.core/str": 62,
}

# Direct call -> (Lean function, arity) for plain kernel functions.
CORE_CALLS = {
    "clojure.core/ex-data": ("Clj.exDataV", 1),
    "clojure.core/ex-message": ("Clj.exMessageV", 1),
    "clojure.core/ex-cause": ("Clj.exCauseV", 1),
    "clojure.core/+": ("Clj.add", 2),
    "clojure.core/-": ("Clj.minus", 2),
    "clojure.core/*": ("Clj.multiply", 2),
    "clojure.core/inc": ("Clj.inc", 1),
    "clojure.core/dec": ("Clj.dec", 1),
    "clojure.core/<": ("Clj.lt", 2),
    "clojure.core/>": ("Clj.gt", 2),
    "clojure.core/<=": ("Clj.lte", 2),
    "clojure.core/>=": ("Clj.gte", 2),
    "clojure.core/nth": ("Clj.nthV", 2),
    "clojure.core/contains?": ("Clj.containsV", 2),
    "clojure.core/disj": ("Clj.disjV", 2),
    "clojure.core/set": ("Clj.setV", 1),
    "clojure.core/assoc": ("Clj.assocV", 3),
    "clojure.core/dissoc": ("Clj.dissocV", 2),
    "clojure.core/keys": ("Clj.keysV", 1),
    "clojure.core/vals": ("Clj.valsV", 1),
    "clojure.core/merge": ("Clj.merge2V", 2),
    "clojure.core/select-keys": ("Clj.selectKeysV", 2),
    "clojure.core/transient": ("Clj.transientV", 1),
    "clojure.core/persistent!": ("Clj.persistentV", 1),
    "clojure.core/assoc!": ("Clj.assocV", 3),
    # the world has no dynamic bindings: conveying them (`bound-fn`) is the identity
    "clojure.core/bound-fn*": ("Clj.boundFnV", 1),
    # transients are persistent values here (`transient` and `persistent!` are the identity)
    "clojure.core/conj!": ("Clj.conjV", 2),
    # metadata is not modeled
    "clojure.core/with-meta": ("Clj.withMetaV", 2),
}

# Calls that ask the world for an effect (Clj.Eff): the Lean function already returns a program.
CORE_EFF = {
    "clojure.core/atom": ("Clj.atomV", 1),
    "clojure.core/reset!": ("Clj.resetV", 2),
    "clojure.core/compare-and-set!": ("Clj.casV", 3),
    "clojure.core/future-call": ("Clj.futureCallV", 1),
    "clojure.core/promise": ("Clj.promiseV", 0),
    "clojure.core/deliver": ("Clj.deliverV", 2),
    "clojure.core/ref": ("Clj.refV", 1),
    "clojure.core/ensure": ("Clj.ensureV", 1),
    "clojure.core/ref-set": ("Clj.refSetV", 2),
}

# Heap objects `new` builds: class -> its fields, from the constructor's arguments.
HEAP_NEW = {
    "java.lang.Object": [],
    "clojure.lang.Volatile": ["val"],
}

# Static fields read as values: the empty collections.
STATIC_FIELDS = {
    ("clojure.lang.PersistentArrayMap", "EMPTY"): "Value.mapv []",
    ("clojure.lang.PersistentHashMap", "EMPTY"): "Value.mapv []",
    ("clojure.lang.PersistentVector", "EMPTY"): "Value.vec []",
    ("clojure.lang.PersistentList", "EMPTY"): "Value.lst []",
    ("clojure.lang.PersistentHashSet", "EMPTY"): "Value.setv []",
    ("java.lang.Long", "MAX_VALUE"): "Value.long 9223372036854775807",
    ("java.lang.Long", "MIN_VALUE"): "Value.long (-9223372036854775808)",
    ("java.util.concurrent.TimeUnit", "NANOSECONDS"): 'Clj.timeUnitV "NANOSECONDS"',
    ("java.util.concurrent.TimeUnit", "MICROSECONDS"): 'Clj.timeUnitV "MICROSECONDS"',
    ("java.util.concurrent.TimeUnit", "MILLISECONDS"): 'Clj.timeUnitV "MILLISECONDS"',
    ("java.util.concurrent.TimeUnit", "SECONDS"): 'Clj.timeUnitV "SECONDS"',
    ("java.util.concurrent.TimeUnit", "MINUTES"): 'Clj.timeUnitV "MINUTES"',
}

# Constructors that are Lean functions of their arguments: (class, parameter types) -> function.
NEW_M = {
    ("java.util.concurrent.locks.ReentrantLock", ("boolean",)): "Clj.reentrantLockNewV",
    ("java.util.concurrent.locks.ReentrantLock", ()): "Clj.reentrantLockNewV (Value.bool false)",
    ("java.util.concurrent.ThreadPoolExecutor",
     ("int", "int", "long", "java.util.concurrent.TimeUnit", "java.util.concurrent.BlockingQueue")): "Clj.tpeNewV",
}

# Heap objects by (class, constructor parameter types) -> their fields, from the arguments: the
# JDK's threads and latches, whose methods are world effects (Clj/Sched.lean).
HEAP_NEW_CTOR = {
    ("java.lang.Thread", ("java.lang.Runnable",)): ["target"],
    ("java.lang.Thread", ("java.lang.Runnable", "java.lang.String")): ["target", "name"],
    ("java.lang.Thread", ("java.lang.ThreadGroup", "java.lang.Runnable")): ["group", "target"],
    ("java.lang.Thread", ("java.lang.ThreadGroup", "java.lang.Runnable", "java.lang.String")): ["group", "target", "name"],
    ("java.lang.ThreadGroup", ("java.lang.String",)): ["name"],
    ("java.util.concurrent.CountDownLatch", ("int",)): ["count"],
    # a soft reference is a strong one: no collection is modeled
    ("java.lang.ref.SoftReference", ("java.lang.Object",)): ["referent"],
}

# Java instance methods by (declaring class, name, arity) -> a Lean function of the target and
# the args.
JAVA_METHODS = {
    ("clojure.lang.Volatile", "reset", 1): "Clj.volatileReset",
    ("clojure.lang.Volatile", "deref", 0): "(fun r => Clj.getF r \"val\")",
    ("java.lang.Thread", "start", 0): "Clj.threadStartV",
    ("java.lang.Thread", "join", 0): "Clj.threadJoinV",
    ("java.lang.Thread", "isAlive", 0): "Clj.threadAliveV",
    ("java.lang.Thread", "interrupt", 0): "Clj.threadInterruptV",
    ("java.lang.ThreadGroup", "interrupt", 0): "Clj.groupInterruptV",
    ("java.util.concurrent.CountDownLatch", "await", 0): "Clj.latchAwaitV",
    ("java.util.concurrent.CountDownLatch", "countDown", 0): "Clj.latchCountDownV",
    ("java.util.concurrent.CountDownLatch", "getCount", 0): "(fun r => Clj.getF r \"count\")",
    ("clojure.lang.IPending", "isRealized", 0): "(Clj.realizedM call)",
    ("java.lang.Iterable", "iterator", 0): "(Clj.iterV call)",
    ("java.util.Iterator", "hasNext", 0): "(Clj.iterHasNextV call)",
    ("java.util.Iterator", "next", 0): "(Clj.iterNextV call)",
    ("java.lang.Runtime", "availableProcessors", 0): "Clj.availableProcessorsV",
    ("java.util.concurrent.Future", "cancel", 1): "Clj.futureCancelV",
    ("java.lang.ref.SoftReference", "get", 0): "(fun r => Clj.getF r \"referent\")",
    ("java.lang.ref.Reference", "get", 0): "(fun r => Clj.getF r \"referent\")",
    ("java.util.concurrent.locks.ReentrantLock", "lock", 0): "Clj.lockV",
    ("java.util.concurrent.locks.ReentrantLock", "unlock", 0): "Clj.unlockV",
    ("java.util.concurrent.locks.ReentrantLock", "newCondition", 0): "Clj.newConditionV",
    ("java.util.concurrent.locks.Lock", "lock", 0): "Clj.lockV",
    ("java.util.concurrent.locks.Lock", "unlock", 0): "Clj.unlockV",
    ("java.util.concurrent.locks.Condition", "awaitNanos", 1): "Clj.condAwaitNanosV",
    ("java.util.concurrent.locks.Condition", "await", 0): "Clj.condAwaitV",
    ("java.util.concurrent.locks.Condition", "signal", 0): "Clj.condSignalV",
    ("java.util.concurrent.locks.Condition", "signalAll", 0): "Clj.condSignalAllV",
    ("java.util.concurrent.TimeUnit", "toNanos", 1): "Clj.timeUnitToNanosV",
    ("java.util.concurrent.ThreadPoolExecutor", "allowCoreThreadTimeOut", 1): "Clj.tpeAllowCoreTimeOutV",
    ("java.util.concurrent.Executor", "execute", 1): "(Clj.tpeExecuteV call)",
    ("java.util.concurrent.ThreadPoolExecutor", "execute", 1): "(Clj.tpeExecuteV call)",
}

# Exception classes `new` builds (Clj.exceptionParents).
EXCEPTION_CLASSES = {
    "java.lang.Exception", "java.lang.RuntimeException", "java.lang.IllegalArgumentException",
    "java.lang.IllegalStateException", "java.lang.ArithmeticException",
    "java.lang.UnsupportedOperationException", "java.lang.Error", "java.lang.AssertionError",
    "java.lang.Throwable", "java.lang.NullPointerException", "java.lang.ClassCastException",
    "java.lang.IndexOutOfBoundsException",
}

# Lazy-aware: M functions over the dispatcher (`Clj.seqM call x`); lazy seqs are not realized.
CORE_M = {
    "clojure.core/nth": ("Clj.nthM call", 2),
    "clojure.core/count": ("Clj.countM call", 1),
    "clojure.core/get": ("Clj.getM call", 2),
    "clojure.core/peek": ("Clj.peekM call", 1),
    "clojure.core/conj": ("Clj.conjM call", 2),
    "clojure.core/deref": ("Clj.derefM call", 1),
    "clojure.core/seq": ("Clj.seqM call", 1),
    "clojure.core/first": ("Clj.firstM call", 1),
    "clojure.core/rest": ("Clj.moreM call", 1),
    "clojure.core/next": ("Clj.nextM call", 1),
    "clojure.core/second": ("Clj.secondM call", 1),
    "clojure.core/cons": ("Clj.consM", 2),
    "clojure.core/=": ("Clj.equivM call", 2),
}
STATIC_M = {
    ("clojure.lang.RT", "nth"): ("Clj.nthM call", 2),
    ("clojure.lang.Util", "identical"): ("(fun a b => liftRun (Clj.identicalRun a b))", 2),
    ("clojure.lang.RT", "seq"): ("Clj.seqM call", 1),
    ("clojure.lang.RT", "first"): ("Clj.firstM call", 1),
    ("clojure.lang.RT", "more"): ("Clj.moreM call", 1),
    ("clojure.lang.RT", "next"): ("Clj.nextM call", 1),
    ("clojure.lang.RT", "second"): ("Clj.secondM call", 1),
    ("clojure.lang.RT", "cons"): ("Clj.consM", 2),
    ("clojure.lang.Util", "equiv"): ("Clj.equivM call", 2),
    ("clojure.lang.Iterate", "create"): ("Clj.iterateSeq", 2),
    ("clojure.lang.Repeat", "create"): ("Clj.repeatSeq", 1),
    ("clojure.lang.LazilyPersistentVector", "create"): ("Clj.vecM call", 1),
    ("clojure.lang.RT", "toArray"): ("Clj.toArrayM call", 1),
    ("clojure.lang.RT", "count"): ("Clj.countM call", 1),
    ("clojure.lang.Util", "hasheq"): ("Clj.hashM call", 1),
    ("clojure.lang.RT", "peek"): ("Clj.peekM call", 1),
    ("clojure.lang.RT", "conj"): ("Clj.conjM call", 2),
    ("clojure.lang.RT", "aget"): ("Clj.agetM", 2),
    ("clojure.lang.RT", "aset"): ("Clj.asetM", 3),
    ("clojure.lang.RT", "alength"): ("Clj.alengthM", 1),
    ("clojure.lang.RT", "object_array"): ('Clj.arrayOfM call "java.lang.Object" Value.nil', 1),
    ("clojure.lang.Numbers", "int_array"): ('Clj.arrayOfM call "int" (Value.long 0)', 1),
    ("clojure.lang.Numbers", "long_array"): ('Clj.arrayOfM call "long" (Value.long 0)', 1),
    ("java.util.Arrays", "binarySearch"): ("Clj.binarySearchM", 2),
}
# Static calls whose arity picks the Lean function.
STATIC_M_ARITY = {
    ("clojure.lang.RT", "get", 2): "Clj.getM call",
    ("clojure.lang.RT", "get", 3): "Clj.getOrM call",
    ("clojure.lang.RT", "nth", 3): "Clj.nthOrM call",
}

# `<` and its kin over 1 or 3+ arguments: each adjacent pair in turn (core.clj's variadic arity).
CMP_CHAIN = {
    "clojure.core/<": "Clj.lt",
    "clojure.core/>": "Clj.gt",
    "clojure.core/<=": "Clj.lte",
    "clojure.core/>=": "Clj.gte",
}

# Run kernels called with all their arguments as one list.
RUN_LIST = {
    "clojure.core/list": "Clj.listOfV",
    "clojure.core/ex-info": "Clj.exInfoV",
    "clojure.core/str": "Clj.strV",
}

# core.async (1.9.865) calls that ask for effects, or build buffers.
ASYNC_FIXED = {
    "clojure.core.async/>!!": ("Clj.putBlockingV", 2),
    "clojure.core.async/<!!": ("Clj.takeBlockingV", 1),
    "clojure.core.async/offer!": ("Clj.offerV", 2),
    "clojure.core.async/poll!": ("Clj.pollV", 1),
    "clojure.core.async/close!": ("Clj.closeChanV", 1),
}
# Called with all their arguments as one list.
ASYNC_LIST = {
    "clojure.core.async/chan": "Clj.chanV",
    "clojure.core.async/promise-chan": "Clj.promiseChanV",
    "clojure.core.async/thread-call": "Clj.threadCallV",
}
ASYNC_BUFFERS = {
    "clojure.core.async/buffer": "clojure.core.async.impl.buffers.FixedBuffer",
    "clojure.core.async/dropping-buffer": "clojure.core.async.impl.buffers.DroppingBuffer",
    "clojure.core.async/sliding-buffer": "clojure.core.async.impl.buffers.SlidingBuffer",
}

# Calls with a function and rest arguments that ask for effects: (f ref fn & args).
CORE_EFF_HOF = {
    "clojure.core/swap!": "Clj.swapV",
    "clojure.core/alter": "Clj.alterV",
    "clojure.core/commute": "Clj.commuteV",
}

# Static calls that ask for effects: `dosync` expands to LockingTransaction.runInTransaction.
STATIC_EFF = {
    ("clojure.lang.LockingTransaction", "runInTransaction"): ("Clj.txRunV", 1),
    ("java.lang.Thread", "sleep"): ("Clj.sleepV", 1),
    ("java.lang.Thread", "interrupted"): ("Clj.threadInterruptedV", 0),
}

# Higher-order kernel calls: the dispatcher (`call`) is the first Lean argument.
CORE_HOF = {
    "clojure.core/sort": {1: "Clj.sort1M", 2: "Clj.sort2M"},
    "clojure.core/reduce": {3: "Clj.reduceM", 2: "Clj.reduce2M"},
    # on collections that are not folders, reducers' reduce is coll-reduce: reduce
    "clojure.core.reducers/reduce": {3: "Clj.reduceV", 2: "Clj.reduce2V"},
    "clojure.core/map": {2: "Clj.mapV"},
    "clojure.core/mapv": {2: "Clj.mapvV"},
    "clojure.core/filter": {2: "Clj.filterV"},
    "clojure.core/every?": {2: "Clj.everyV"},
    "clojure.core/reduce-kv": {3: "Clj.reduceKvV"},
}

# Resolved static call -> (Lean function, arity).
STATIC_CALLS = {
    ("clojure.lang.Numbers", "add"): ("Clj.add", 2),
    ("clojure.lang.Numbers", "minus"): ("Clj.minus", 2),
    ("clojure.lang.Numbers", "min"): ("Clj.minV", 2),
    ("clojure.lang.RT", "subvec"): ("Clj.subvecV", 3),
    ("clojure.lang.Numbers", "max"): ("Clj.maxV", 2),
    ("clojure.lang.Numbers", "multiply"): ("Clj.multiply", 2),
    ("clojure.lang.Numbers", "inc"): ("Clj.inc", 1),
    ("clojure.lang.Numbers", "unchecked_inc"): ("Clj.uncheckedIncV", 1),
    ("clojure.lang.Numbers", "unchecked_int_add"): ("Clj.uncheckedIntAddV", 2),
    ("clojure.lang.Numbers", "unchecked_int_inc"): ("(fun x => Clj.uncheckedIntAddV x (Value.long 1))", 1),
    ("clojure.lang.RT", "box"): ("Clj.boundFnV", 1),
    ("clojure.lang.RT", "isReduced"): ("Clj.isReducedV", 1),
    ("java.lang.System", "nanoTime"): ("Clj.nanoTimeV", 0),
    ("java.lang.Runtime", "getRuntime"): ("Clj.runtimeV", 0),
    ("clojure.lang.Numbers", "quotient"): ("Clj.quotV", 2),
    ("clojure.lang.Numbers", "and"): ("Clj.bitAndV", 2),
    ("clojure.lang.Numbers", "or"): ("Clj.bitOrV", 2),
    ("clojure.lang.Numbers", "incP"): ("Clj.inc", 1),
    ("clojure.lang.Numbers", "decP"): ("Clj.dec", 1),
    ("clojure.lang.RT", "uncheckedLongCast"): ("Clj.longCastV", 1),
    ("clojure.lang.RT", "longCast"): ("Clj.longCastV", 1),
    ("clojure.lang.RT", "intCast"): ("Clj.intCastV", 1),
    ("clojure.lang.RT", "booleanCast"): ("Clj.booleanCastV", 1),
    ("clojure.lang.Numbers", "isZero"): ("Clj.isZeroV", 1),
    ("clojure.lang.Numbers", "isPos"): ("Clj.isPosV", 1),
    ("clojure.lang.Numbers", "isNeg"): ("Clj.isNegV", 1),
    ("clojure.lang.Numbers", "remainder"): ("Clj.remV", 2),
    ("clojure.lang.Numbers", "dec"): ("Clj.dec", 1),
    ("clojure.lang.Numbers", "lt"): ("Clj.lt", 2),
    ("clojure.lang.Numbers", "gt"): ("Clj.gt", 2),
    ("clojure.lang.Numbers", "lte"): ("Clj.lte", 2),
    ("clojure.lang.Numbers", "gte"): ("Clj.gte", 2),
    ("clojure.lang.Numbers", "equiv"): ("Clj.equivV", 2),
    ("clojure.lang.RT", "count"): ("Clj.countV", 1),
    ("clojure.lang.RT", "inc"): ("Clj.inc", 1),
    ("clojure.lang.RT", "dec"): ("Clj.dec", 1),
    ("clojure.lang.RT", "nth"): ("Clj.nthV", 2),
    ("clojure.lang.RT", "get"): ("Clj.getV", 2),
}


class Unsupported(Exception):
    pass


def lq(s):
    """A Lean string literal."""
    return ('"' + s.replace("\\", "\\\\").replace('"', '\\"')
            .replace("\n", "\\n").replace("\t", "\\t").replace("\r", "\\r") + '"')


def unwrap_meta(e):
    while isinstance(e, dict) and e.get("op") == "meta":
        e = e["expr"]
    return e


def is_dict(x):
    return isinstance(x, dict)


def lower_letfn(ir):
    """`letfn` as a `let` over a heap cell: the cell is made first, each fn reads its siblings
    (and itself) from it, and once every fn is made the cell is filled. Rewrites the IR in place."""
    counter = [20000000]

    def rewrite_refs(x, group, cell):
        if isinstance(x, list):
            return [rewrite_refs(y, group, cell) for y in x]
        if not is_dict(x):
            return x
        if x.get("op") == "local" and x.get("id") in group:
            return {"op": "letfn-ref", "cell": cell, "key": str(x["id"]), "sym": x.get("sym")}
        return {k: rewrite_refs(v, group, cell) for k, v in x.items()}

    def walk(x):
        if isinstance(x, list):
            return [walk(y) for y in x]
        if not is_dict(x):
            return x
        x = {k: walk(v) for k, v in x.items()}
        if x.get("op") != "letfn":
            return x
        counter[0] += 2
        cell, done = counter[0], counter[0] + 1
        group = {i["id"] for i in x["inits"]}
        inits = [{"id": cell, "sym": "letfn", "init": {"op": "letfn-cell"}}]
        for i in x["inits"]:
            inits.append({"id": i["id"], "sym": i["sym"], "init": rewrite_refs(i["init"], group, cell)})
        inits.append({"id": done, "sym": "letfn-done",
                      "init": {"op": "letfn-set", "cell": cell, "locals": sorted(group)}})
        return {"op": "let", "inits": inits, "body": x["body"]}

    ir["forms"] = walk(ir.get("forms", []))
    return ir


# Vars modeled as other vars: clojure.datafy/datafy is the protocol's datafy plus metadata
# (`::obj`, `::class`), and metadata is not modeled.
MODELED_ALIASES = {
    "clojure.datafy/datafy": "clojure.core.protocols/datafy",
}


def resolve_aliases(irs):
    """A def whose value is another var (`(def reduce1 reduce0)`): its uses name the other var.
    Rewrites the IRs in place."""
    aliases = dict(MODELED_ALIASES)
    for ir in irs:
        for form in ir.get("forms", []):
            e = unwrap_meta(form.get("expr")) if is_dict(form) and form.get("op") == "form" else None
            if is_dict(e) and e.get("op") == "def":
                init = unwrap_meta(e.get("init"))
                if is_dict(init) and init.get("op") == "var":
                    aliases[f"{e['ns']}/{e['name']}"] = init["name"]

    def target(n, depth=0):
        return target(aliases[n], depth + 1) if n in aliases and depth < 20 else n

    def walk(x):
        if isinstance(x, list):
            for y in x:
                walk(y)
        elif is_dict(x):
            if x.get("op") == "var" and x.get("name") in aliases:
                x["name"] = target(x["name"])
            for v in x.values():
                walk(v)
    for ir in irs:
        walk(ir.get("forms", []))
    return irs


class Gen:
    def __init__(self, irs, cases, only=None, name=""):
        irs = resolve_aliases([lower_letfn(ir) for ir in irs])
        self.jlink = None       # a java2lean link table (--java), if linked
        self.value_defs = set() # defs whose value is not a fn: thunks
        self.irs = irs
        self.cases = cases
        self.only = only      # None = all defs; otherwise a set of "ns/name"
        self.name = name
        self.ns = "Gen" + name
        self.fn_ids = {}       # id(fn-json) -> generated id
        self.fns = []          # [{"id", "fn", "def"}]
        self.def_names = {}    # "ns/name" -> generated id
        self.def_meta = []     # coverage for top-level defs
        self.next_id = 100
        self.externals = {}    # generated id -> [ {"what", "line"} ]
        self.captures = {}     # generated id -> [local id]
        self.recur_stack = []  # [{"name", "fuel", "params"}]
        self.next_loop_id = 0
        self.go_fns = set()    # generated ids of go blocks' fns (tool/analyze.clj `model-go!`)
        self.protocol_vars = {}  # "ns/m" -> {"protocol", "on", "method"} (protocol methods)
        self.types = {}        # class -> deftype node (deftype, defrecord)
        self.extends = []      # (class or "nil", protocol var, {method kw: fn node})
        self.dispatch = {}     # protocol method var -> generated id of its dispatcher

    # ------------------------------------------------------------ collection

    def collect_types(self):
        """Every form, defs or not: protocol method vars, deftype/defrecord types, `extend`
        calls (extend-type, extend-protocol); and each reify's methods as fns."""
        def walk(e, top):
            if isinstance(e, list):
                for x in e:
                    walk(x, top)
                return
            if not is_dict(e):
                return
            op = e.get("op")
            if op == "var" and "protocol" in e:
                self.protocol_vars[e["name"]] = {"protocol": e["protocol"], "on": e["on"],
                                                 "method": e["method"]}
            if op == "deftype":
                self.types[e["class"]] = e
            if op == "reify" and "fns" not in e:
                e["fns"] = [{"key": f"{iface}/{name}", "fn": fn}
                            for (iface, name), fn in self.method_fns(e).items()]
            if op == "invoke" and top:
                f = unwrap_meta(e.get("f"))
                args = e.get("args") or []
                if (is_dict(f) and f.get("op") == "var" and f.get("name") == "clojure.core/extend"
                        and len(args) == 3):
                    c, pv, m = (unwrap_meta(a) for a in args)
                    if (is_dict(c) and c.get("op") == "const" and c.get("type") in ("class", "nil")
                            and is_dict(pv) and pv.get("op") == "var"
                            and is_dict(m) and m.get("op") == "const" and m.get("type") == "map-expr"):
                        kvs = m.get("args", [])
                        fns = {}
                        for k, v in zip(kvs[0::2], kvs[1::2]):
                            v = unwrap_meta(v)
                            if (is_dict(k) and k.get("type") == "keyword" and is_dict(v)
                                    and v.get("op") == "fn"):
                                fns[k["v"]] = v
                        cls = c["v"] if c.get("type") == "class" else "nil"
                        self.extends.append((cls, pv["name"], fns))
            for k, v in e.items():
                if k in ("line", "column", "sym", "name", "tag", "file", "op"):
                    continue
                walk(v, top and op in ("body",))
        for ir in self.irs:
            for form in ir.get("forms", []):
                if form.get("op") == "form":
                    walk(form.get("expr"), True)

    def method_fns(self, t):
        """A type's methods as fns of this and the params, one fn per method name (its
        arities its methods); a deftype's fields bound from this first."""
        groups = {}
        for m in t.get("methods", []):
            for iface in m.get("interfaces", []) or [None]:
                groups.setdefault((iface, m["name"]), []).append(m)
        out = {}
        for key, ms in groups.items():
            methods = []
            for m in ms:
                body = m["body"]
                mutable = {fl["id"]: fl["sym"] for fl in t.get("fields", []) if fl.get("mutable")}
                if mutable and m.get("this") is not None:
                    # a mutable field is read from and written to the instance where it is used
                    body = mutable_fields(body, mutable, m["this"])
                if t.get("fields") and m.get("this") is not None:
                    # a record's hash caches are not kept: they read as unset (-1)
                    body = {"op": "let", "inits": [
                        {"id": fl["id"], "sym": fl["sym"],
                         "init": ({"op": "const", "type": "long", "v": -1}
                                  if fl["sym"] in ("__hash", "__hasheq") else
                                  {"op": "field", "field": fl["sym"],
                                   "target": {"op": "local", "id": m["this"], "sym": "this"}})}
                        for fl in t["fields"] if not fl.get("mutable")], "body": body}
                req = ([m["this"]] if m.get("this") is not None else []) + m["params"]
                methods.append({"req": req, "rest": None, "body": body})
            out[key] = {"op": "fn", "line": None, "name": f"{t['class']}.{key[1]}", "methods": methods}
        return out

    def collect_dispatch(self):
        """Each protocol method's implementations, as fns, and its dispatcher."""
        ons = {v["on"] for v in self.protocol_vars.values()}
        self.impls = {}  # protocol method var -> [(class, fid)]
        by_on_method = {(v["on"], v["method"]): name for name, v in self.protocol_vars.items()}
        for cls, t in sorted(self.types.items()):
            fns = self.method_fns(t)
            for (iface, mname), fn in sorted(fns.items(), key=lambda kv: (str(kv[0][0]), kv[0][1])):
                if iface in ons and (iface, mname) in by_on_method:
                    fid = self.collect_fn(fn, None)
                    self.impls.setdefault(by_on_method[(iface, mname)], []).append((cls, fid))
        # every deftype method by (class, name): the runtime and Java call them (ids 96, 97)
        self.iface_methods = {}
        if True:
            for cls, t in sorted(self.types.items()):
                if self.is_record(cls):
                    continue
                for (iface, mname), fn in sorted(self.method_fns(t).items(), key=lambda kv: (str(kv[0][0]), kv[0][1])):
                    # by arity (the args after `this`): an interface method's name can recur
                    # with other arities (Function.apply, BiFunction.apply)
                    fid = None
                    for m in fn.get("methods", []):
                        n = len(m.get("req", [])) - 1
                        if (cls, mname, n) not in self.iface_methods:
                            if fid is None:
                                fid = self.collect_fn(fn, None)
                            self.iface_methods[(cls, mname, n)] = fid
        for cls, pvar, fns in self.extends:
            for kw, fn in fns.items():
                mvar = pvar.rsplit("/", 1)[0] + "/" + kw
                if mvar in self.protocol_vars:
                    fid = self.collect_fn(fn, None)
                    self.impls.setdefault(mvar, []).append((cls, fid))
        for name in sorted(self.protocol_vars):
            fid = self.next_id
            self.next_id += 1
            self.dispatch[name] = fid
            self.fns.append({"id": fid, "fn": None, "def": name, "dispatch": name})
            self.externals[fid] = []
            self.captures[fid] = []

    def collect(self):
        self.collect_types()
        for ir in self.irs:
            for form in ir.get("forms", []):
                if form.get("op") != "form":
                    continue
                e = unwrap_meta(form.get("expr"))
                if not is_dict(e) or e.get("op") != "def":
                    # Top-level non-def forms (a `comment`, a test call) are not program code
                    # for this slice; they are recorded as ignored, not translated. A macro's
                    # expansion can define fns inside one, as defrecord does `->R` and `map->R`.
                    for d in self.nested_defs(e):
                        self.collect_def(ir, d)
                    continue
                self.collect_def(ir, e)
        if getattr(self, "closure", False):
            self.close_over()
        self.collect_dispatch()

    def hand_modeled(self, name):
        return (name in CORE_CALLS or name in CORE_M or name in CORE_HOF or name in CORE_EFF
                or name in CORE_EFF_HOF or name in RUN_LIST or name in ASYNC_FIXED
                or name in ASYNC_LIST or name in ASYNC_BUFFERS
                or name in ("clojure.core/get", "clojure.core/apply", "clojure.core/conj"))

    def close_over(self):
        """--closure: the defs the selected ones use (calls and fn values), not hand-modeled,
        found in the IR, transitively."""
        avail = {}
        for ir in self.irs:
            for form in ir.get("forms", []):
                e = unwrap_meta(form.get("expr")) if form.get("op") == "form" else None
                if is_dict(e) and e.get("op") != "def":
                    # fns a macro's expansion defines inside a top-level form (definterface+)
                    for d in self.nested_defs(e):
                        avail.setdefault(f"{d['ns']}/{d['name']}", (ir, d))
                if is_dict(e) and e.get("op") == "def":
                    init = unwrap_meta(e.get("init"))
                    if is_dict(init) and init.get("op") not in (None, "const") or (
                            is_dict(init) and init.get("op") == "const" and init.get("type") != "nil"):
                        avail[f"{e['ns']}/{e['name']}"] = (ir, e)
        def refs(e, out):
            if isinstance(e, list):
                for x in e:
                    refs(x, out)
                return
            if not is_dict(e):
                return
            if e.get("op") == "var":
                out.add(e["name"])
            # a hand-modeled kernel called with an arity it does not model: its source instead
            fn = unwrap_meta(e.get("f")) if e.get("op") == "invoke" else None
            if (is_dict(fn) and fn.get("op") == "var" and fn["name"] in CORE_HOF
                    and len(e.get("args", [])) not in CORE_HOF[fn["name"]]):
                fallback.add(fn["name"])
            for k, v in e.items():
                if k not in ("line", "column", "sym", "tag", "file", "op", "meta"):
                    refs(v, out)
        fallback = set()
        while True:
            want = set()
            for f in list(self.fns):
                if f.get("fn") is not None:
                    refs(f["fn"], want)
            # what protocol implementations (extend) and deftype methods use
            for _cls, _pvar, fns in self.extends:
                for fn in fns.values():
                    refs(fn, want)
            for _cls, t in self.types.items():
                for fn in self.method_fns(t).values():
                    refs(fn, want)
            new = [n for n in sorted(want) if n in avail and n not in self.def_names
                   and n not in self.protocol_vars and (not self.hand_modeled(n) or n in fallback)]
            if not new:
                return
            for n in new:
                ir, e = avail[n]
                self.collect_def(ir, e, force=True)

    def nested_defs(self, e):
        """Defs of fns inside a top-level form that is not itself a def (outside fns of defs)."""
        out = []
        def walk(x):
            if isinstance(x, list):
                for y in x:
                    walk(y)
                return
            if not is_dict(x):
                return
            if x.get("op") == "def":
                init = unwrap_meta(x.get("init"))
                if is_dict(init) and init.get("op") == "fn":
                    out.append(x)
                return
            if x.get("op") in ("deftype", "reify"):
                return
            for k, v in x.items():
                if k not in ("line", "column", "sym", "name", "tag", "file", "op", "meta"):
                    walk(v)
        walk(e)
        return out

    def collect_def(self, ir, e, force=False):
        if True:
            if True:
                name = f"{e['ns']}/{e['name']}"
                if self.only is not None and name not in self.only and not force:
                    return
                if name in self.def_names and force:
                    return
                init = unwrap_meta(e.get("init"))
                if init is None or (is_dict(init) and init.get("op") == "const"
                                    and init.get("type") == "nil"):
                    return  # (declare f): the def that follows gives it its fn
                if is_dict(init) and init.get("op") != "fn" and (force or self.only is not None):
                    # a value (`(def empty Map/EMPTY)`): its init, evaluated where the var is used
                    # (a thunk: Clojure evaluates it once when loading; for a static field or a
                    # constant the value is the same)
                    init = {"op": "fn", "line": e.get("line"), "name": f"{e['ns']}$value_{e['name']}",
                            "methods": [{"req": [], "rest": None, "self": None,
                                         "body": {"op": "body", "exprs": [init]}}]}
                    self.value_defs.add(name)
                elif not is_dict(init) or init.get("op") != "fn":
                    raise Unsupported(f"def {name} is not a fn")
                if name in self.def_names:
                    raise Unsupported(f"duplicate def {name}")
                fid = self.collect_fn(init, name)
                self.def_names[name] = fid
                self.mark_go(init)
                self.def_meta.append({
                    "def": name,
                    "file": ir.get("file"),
                    "line": e.get("line"),
                    "fn": fid,
                })

    def mark_go(self, e):
        """The fns `go` expanded to: `(thread-call (fn [] body) :clj2lean/go)`."""
        if isinstance(e, list):
            for x in e:
                self.mark_go(x)
            return
        if not is_dict(e):
            return
        if e.get("op") == "invoke":
            f = e.get("f")
            args = e.get("args") or []
            if (is_dict(f) and f.get("op") == "var" and f.get("name") == "clojure.core.async/thread-call"
                    and len(args) == 2 and is_dict(args[1]) and args[1].get("op") == "const"
                    and args[1].get("v") == "clj2lean/go" and is_dict(args[0])
                    and args[0].get("op") == "fn" and id(args[0]) in self.fn_ids):
                self.go_fns.add(self.fn_ids[id(args[0])])
        for k, v in e.items():
            if k not in ("line", "column", "sym", "name", "tag", "file", "op"):
                self.mark_go(v)

    def collect_fn(self, fn, def_name):
        key = id(fn)
        if key in self.fn_ids:
            return self.fn_ids[key]
        fid = self.next_id
        self.next_id += 1
        self.fn_ids[key] = fid
        self.fns.append({"id": fid, "fn": fn, "def": def_name})
        self.externals[fid] = []
        self.captures[fid] = self.free_vars(fn)
        for m in self.methods(fn):
            for nested in all_fns(m["body"]):
                self.collect_fn(nested, None)
        return fid

    @staticmethod
    def methods(fn):
        return fn.get("methods") or []

    def fn_label(self, fn, fid):
        """For error messages. The compiler numbers anonymous fns' classes by how many it has
        compiled (`fn__195`), which changes with the environment; the number is dropped so the
        translation is the same wherever it is generated."""
        name = fn.get("name")
        return re.sub(r"__\d+", "", name) if name else f"fn_{fid}"

    def free_vars(self, fn):
        """The locals a fn captures from enclosing scopes: all locals read in its bodies that
        are not bound by the fn itself or by a nested binder. Sorted for deterministic envs."""
        out = set()
        for m in self.methods(fn):
            bound = set(m["req"]) | ({m["rest"]} if m.get("rest") is not None else set())
            if m.get("self") is not None:
                bound.add(m["self"])
            out |= self.free(m["body"], bound)
        return sorted(out)

    def free(self, e, bound):
        if isinstance(e, list):
            out = set()
            for x in e:
                out |= self.free(x, bound)
            return out
        if not is_dict(e):
            return set()
        op = e.get("op")
        if op == "local":
            return {e["id"]} - bound
        if op == "letfn-ref":
            return {e["cell"]} - bound
        if op == "letfn-set":
            return ({e["cell"]} | set(e["locals"])) - bound
        if op in ("let", "loop"):
            out = set()
            inner = set(bound)
            for init in e.get("inits", []):
                out |= self.free(init["init"], inner)
                inner.add(init["id"])
            return out | self.free(e["body"], inner)
        if op == "fn":
            out = set()
            for m in self.methods(e):
                params = set(m["req"])
                if m.get("rest") is not None:
                    params.add(m["rest"])
                if m.get("self") is not None:
                    params.add(m["self"])
                out |= self.free(m["body"], bound | params)
            return out
        if op == "meta":
            return set()
        if op == "reify":
            return self.free(e.get("fns", []), bound)
        if op == "deftype":
            return set()
        if op == "try":
            out = self.free(e["body"], bound)
            for c in e.get("catches", []):
                out |= self.free(c["body"], bound | {c["local"]})
            if e.get("finally") is not None:
                out |= self.free(e["finally"], bound)
            return out
        out = set()
        for k, v in e.items():
            if k in ("line", "column", "sym", "name", "tag", "file", "op"):
                continue
            out |= self.free(v, bound)
        return out

    # ------------------------------------------------------------ dependencies

    def deps(self, fid):
        fn = next(f for f in self.fns if f["id"] == fid)["fn"]
        out = set()
        if fn is None:
            return out

        def go(e):
            if isinstance(e, list):
                for x in e:
                    go(x)
                return
            if not is_dict(e):
                return
            op = e.get("op")
            if op == "fn":
                out.add(self.fn_ids[id(e)])
                return
            if op == "invoke":
                f = unwrap_meta(e.get("f"))
                if is_dict(f) and f.get("op") == "var" and f.get("name") in self.def_names:
                    out.add(self.def_names[f["name"]])
                if is_dict(f) and f.get("op") == "fn":
                    out.add(self.fn_ids[id(f)])
            for k, v in e.items():
                if k in ("meta",):
                    continue
                go(v)

        for m in self.methods(fn):
            go(m["body"])
        out.discard(fid)
        return out

    def order(self):
        state = {}
        out = []

        def visit(fid):
            s = state.get(fid, 0)
            if s == 1:
                return  # a cycle: the call that closes it goes through `call` (emit_def_call)
            if s == 2:
                return
            state[fid] = 1
            for d in sorted(self.deps(fid)):
                visit(d)
            state[fid] = 2
            out.append(fid)

        for f in self.fns:
            visit(f["id"])
        return out

    # ------------------------------------------------------------ emission

    def emit_expr(self, e, env, fid):
        e = unwrap_meta(e)
        if not is_dict(e):
            raise Unsupported(f"expected an expression, got {e!r}")
        op = e.get("op")
        if op == "const":
            return self.emit_const(e, env, fid)
        if op == "local":
            if e["id"] not in env:
                raise Unsupported(f"line {e.get('line')}: local {e.get('sym')} is not in scope")
            return f"pure {env[e['id']]}"
        if op == "var":
            return self.emit_var(e, fid)
        if op == "static-field" and self.jlink is not None and e.get("class") in self.jlink["classes"]:
            cls, name = e["class"], e.get("field") or e.get("name")
            owner = self.jstatic_owner(cls, name)
            jm = self.jlink["module"]
            return do_block([f"let s ← {jm}.statics call {lq(owner)}", f"Clj.getF s {lq(name + '@' + owner)}"])
        if op == "static-field" and (e.get("class"), e.get("field") or e.get("name")) in STATIC_FIELDS:
            return f"pure ({STATIC_FIELDS[(e.get('class'), e.get('field') or e.get('name'))]})"
        if op == "letfn-cell":
            return 'Clj.newObj "clj2lean.LetFn" []'
        if op == "letfn-ref":
            return f"Clj.getF {env[e['cell']]} {lq(e['key'])}"
        if op == "letfn-set":
            stmts = [f"let _ ← Clj.setF {env[e['cell']]} {lq(str(l))} {env[l]}" for l in e["locals"]]
            return do_block(stmts + ["pure Value.nil"])
        if op == "monitor-enter":
            return do_block([f"let x ← ({self.emit_expr(e['target'], env, fid)})", "Clj.monitorEnterV x"])
        if op == "monitor-exit":
            return do_block([f"let x ← ({self.emit_expr(e['target'], env, fid)})", "Clj.monitorExitV x"])
        if op == "body":
            xs = e.get("exprs", [])
            if not xs:
                return "pure Value.nil"
            if len(xs) == 1:
                return self.emit_expr(xs[0], env, fid)
            stmts = [f"let _ ← ({self.emit_expr(x, env, fid)})" for x in xs[:-1]]
            stmts.append(self.emit_expr(xs[-1], env, fid))
            return do_block(stmts)
        if op == "loop":
            return self.emit_loop(e, env, fid)
        if op == "let":
            inner = dict(env)
            stmts = []
            for init in e.get("inits", []):
                x = f"x{init['id']}"
                stmts.append(f"let {x} ← ({self.emit_expr(init['init'], inner, fid)})")
                inner[init["id"]] = x
            stmts.append(self.emit_expr(e["body"], inner, fid))
            return do_block(stmts)
        if op == "if":
            t = self.emit_expr(e["test"], env, fid)
            a = self.emit_expr(e["then"], env, fid)
            b = self.emit_expr(e["else"], env, fid)
            lines = ["(do", f"  let t ← ({t})", "  if truthy t then"]
            lines.extend(indent_block(a, 4))
            lines.append("  else")
            lines.extend(indent_block(b, 4))
            lines.append(")")
            return "\n".join(lines)
        if op == "recur":
            return self.emit_recur(e, env, fid)
        if op == "static":
            return self.emit_static(e, env, fid)
        if op == "invoke":
            return self.emit_invoke(e, env, fid)
        if op == "fn":
            fid = self.fn_ids[id(e)]
            cap = self.captures.get(fid, [])
            vals = []
            for c in cap:
                if c not in env:
                    raise Unsupported(f"line {e.get('line')}: captured local {c} is not in scope")
                vals.append(env[c])
            return f"pure (Value.closure {fid} [{', '.join(vals)}])"
        if op == "meta":
            return self.emit_expr(e["expr"], env, fid)
        if op == "new":
            return self.emit_new(e, env, fid)
        if op == "reify":
            return self.emit_reify(e, env, fid)
        if op == "field":
            t = self.emit_expr(e["target"], env, fid)
            return do_block([f"let t ← ({t})", f"Clj.fieldM t {lq(self.field_name(e['field']))}"])
        if op == "method":
            key = (e.get("class"), e["method"], len(e.get("args", [])))
            if key in JAVA_METHODS:
                t = self.emit_expr(e["target"], env, fid)
                binds, names = self.bind_args(e.get("args", []), env, fid)
                return do_block([f"let t ← ({t})"] + binds + [f"{JAVA_METHODS[key]} t {' '.join(names)}".rstrip()])
            if e["method"] == "getMessage" and not e.get("args"):
                t = self.emit_expr(e["target"], env, fid)
                return do_block([f"let t ← ({t})", "liftRun (Clj.exMessageV t)"])
            if e.get("sig") and e.get("args"):
                # a resolved Java method: a virtual call, the Java translation's dispatcher
                # (a translated object, a value the JDK models, or back to Clojure's objects: a
                # deftype's method, a Clojure value's own)
                t = self.emit_expr(e["target"], env, fid)
                binds, names = self.bind_args(e.get("args", []), env, fid)
                return do_block([f"let t ← ({t})"] + binds +
                                [f"Clj.jvirt call t {lq(e['class'])} {lq(e['sig'])} [{', '.join(names)}]"])
            if not e.get("args") and not (e.get("sig") and self.method_not_field(e)):
                # (.f x) on a deftype or record field
                t = self.emit_expr(e["target"], env, fid)
                return do_block([f"let t ← ({t})", f"Clj.fieldM t {lq(self.field_name(e['method']))}"])
            if e.get("sig"):
                t = self.emit_expr(e["target"], env, fid)
                return do_block([f"let t ← ({t})",
                                 f"Clj.jvirt call t {lq(e['class'])} {lq(e['sig'])} []"])
            # an unmodeled Java method fails where it runs, not the whole method around it
            self.external(fid, f"instance method .{e['method']}", e.get("line"))
            return f'liftRun (Clj.externalV {lq("unmodeled instance method ." + e["method"])})'
        if op == "import":
            return "pure Value.nil"
        if op == "set!":
            tgt = e["target"]
            if is_dict(tgt) and tgt.get("op") == "field":
                t = self.emit_expr(tgt["target"], env, fid)
                v = self.emit_expr(e["val"], env, fid)
                return do_block([f"let t ← ({t})", f"let v ← ({v})",
                                 f"let _ ← Clj.setF t {lq(tgt['field'])} v", "pure v"])
            raise Unsupported(f"line {e.get('line')}: set! of {tgt.get('op') if is_dict(tgt) else tgt}")
        if op == "the-var":
            # `(var x)`: the var as a value (vars as mutable cells are not modeled)
            return f"pure (Value.jobj \"clojure.lang.Var\" [(\"name\", Value.str {lq(e['name'])})])"
        if op == "instance?":
            x = self.emit_expr(e["expr"], env, fid)
            if self.jlink is not None:
                jm = self.jlink["module"]
                return do_block([f"let x ← ({x})",
                                 f"let b ← Clj.instanceOfM call {lq(e['class'])} x",
                                 f"pure (Value.bool (Clj.truthy b || (!(x matches .nil) && {jm}.isSub (Java.classOf x) {lq(e['class'])})))"])
            return do_block([f"let x ← ({x})", f"Clj.instanceOfM call {lq(e['class'])} x"])
        if op == "kw-invoke":
            t = self.emit_expr(e["target"], env, fid)
            return do_block([f"let t ← ({t})", f"liftRun (Clj.getV t (.kw {lq(e['kw'])}))"])
        if op == "case":
            return self.emit_case(e, env, fid)
        if op == "try":
            return self.emit_try(e, env, fid)
        if op == "throw":
            x = self.emit_expr(e["expr"], env, fid)
            return do_block([f"let x ← ({x})", "Clj.throwV x"])
        if op == "unsupported":
            raise Unsupported(f"line {e.get('line')}: unsupported form {e.get('what')} ({e.get('class')})")
        raise Unsupported(f"line {e.get('line')}: no rule for {op}")

    def emit_case(self, e, env, fid):
        """`case*`: each checked test compared with `=` (Util.equiv) in turn; a bucket the
        compiler does not check (colliding hashes) holds a `condp` over its tests that ends in
        the default, so it can stand last, in the default's place, if there is one."""
        checked = [c for c in e["clauses"] if c.get("check", True)]
        unchecked = [c for c in e["clauses"] if not c.get("check", True)]
        if len(unchecked) > 1:
            raise Unsupported(f"line {e.get('line')}: case with {len(unchecked)} colliding hash buckets")
        last = self.emit_expr(unchecked[0]["then"] if unchecked else e["default"], env, fid)
        x = self.emit_expr(e["expr"], env, fid)
        rest = last
        for c in reversed(checked):
            t = self.emit_expr(c["test"], env, fid)
            a = self.emit_expr(c["then"], env, fid)
            lines = ["(do", f"  let ct ← ({t})", "  if Clj.equiv cx ct then"]
            lines.extend(indent_block(a, 4))
            lines.append("  else")
            lines.extend(indent_block(rest, 4))
            lines.append(")")
            rest = "\n".join(lines)
        return do_block([f"let cx ← ({x})", rest])

    def emit_try(self, e, env, fid):
        """`(try body (catch C e handler)* (finally f)?)`: Clj.tryV."""
        body = self.emit_expr(e["body"], env, fid)
        lines = ["Clj.tryV", "  ("]
        lines.extend(indent_block(body, 4))
        lines.append("  )")
        catches = []
        for c in e.get("catches", []):
            inner = dict(env)
            x = f"x{c['local']}"
            inner[c["local"]] = x
            h = self.emit_expr(c["body"], inner, fid)
            cl = [f"    ({lq(c['class'])}, fun {x} => ("]
            cl.extend(indent_block(h, 6))
            cl.append("    ))")
            catches.append(cl)
        if not catches:
            lines.append("  []")
        else:
            lines.append("  [")
            for i, cl in enumerate(catches):
                if i + 1 < len(catches):
                    cl[-1] += ","
                lines.extend(cl)
            lines.append("  ]")
        if e.get("finally") is None:
            lines.append("  none")
        else:
            f = self.emit_expr(e["finally"], env, fid)
            lines.append("  (some (")
            lines.extend(indent_block(f, 4))
            lines.append("  ))")
        return "\n".join(lines)

    def emit_def_call(self, target, names, fid):
        """A call to a generated fn: direct if it is defined before the caller, else (itself, or
        a fn later in a cycle) through `call`, which carries the fuel."""
        pos = getattr(self, "emit_pos", {})
        if target in pos and fid in pos and pos[target] < pos[fid]:
            return f"fn_{target} call [] [{', '.join(names)}]"
        return f"call (Value.closure {target} []) [{', '.join(names)}]"

    def emit_var(self, e, fid):
        name = e["name"]
        if name in self.dispatch:
            return f"pure (Value.closure {self.dispatch[name]} [])"
        if name in self.value_defs:
            return f"call (Value.closure {self.def_names[name]} []) []"
        if name in self.def_names:
            return f"pure (Value.closure {self.def_names[name]} [])"
        if name in CORE_VALUES:
            return f"pure (Value.closure {CORE_VALUES[name]} [])"
        self.external(fid, f"var {name}", None)
        return f'liftRun (Clj.externalV "unmodeled var: {name}")'

    def external(self, fid, what, line):
        self.externals.setdefault(fid, []).append({"what": what, "line": line})

    def bind_args(self, args, env, fid, prefix="a"):
        lines = []
        names = []
        for i, a in enumerate(args):
            n = f"{prefix}{i}"
            lines.append(f"let {n} ← ({self.emit_expr(a, env, fid)})")
            names.append(n)
        return lines, names

    def emit_loop(self, e, env, fid):
        k = self.next_loop_id
        self.next_loop_id += 1
        name = f"loop_{fid}_{k}"
        inner = dict(env)
        stmts = []
        for init in e.get("inits", []):
            x = f"x{init['id']}"
            stmts.append(f"let {x} ← ({self.emit_expr(init['init'], inner, fid)})")
            inner[init["id"]] = x
        params = [i["id"] for i in e.get("inits", [])]
        self.recur_stack.append({"name": name, "fuel": "nfuel", "params": params})
        try:
            body = self.emit_expr(e["body"], inner, fid)
        finally:
            self.recur_stack.pop()
        pdecl = " ".join(f"(x{p} : Value)" for p in params)
        pnames = " ".join(f"x{p}" for p in params)
        rec = [f"let rec {name} (fuel : Nat) {pdecl} : M Value :=",
               "  match fuel with",
               "  | 0 => .error .fuel",
               "  | nfuel + 1 =>"]
        rec.extend(indent_block(body, 6))
        stmts.append("\n".join(rec))
        stmts.append(f"{name} 1000000 {pnames}".rstrip())
        return do_block(stmts)

    def emit_recur(self, e, env, fid):
        if not self.recur_stack:
            raise Unsupported(f"line {e.get('line')}: recur without a loop/fn target")
        ctx = self.recur_stack[-1]
        if len(e.get("args", [])) != len(ctx["params"]):
            raise Unsupported(f"line {e.get('line')}: recur arity does not match its target")
        binds, names = self.bind_args(e.get("args", []), env, fid)
        return do_block(binds + [f"{ctx['name']} {ctx['fuel']} {' '.join(names)}"])

    def jstatic_owner(self, cls, name):
        """The class declaring static field `name` seen through `cls`: it, or a supertype."""
        todo, seen = [cls], set()
        while todo:
            c = todo.pop(0)
            if c in seen or c not in self.jlink["classes"]:
                continue
            seen.add(c)
            if name in self.jlink["classes"][c]["statics"]:
                return c
            todo.extend(self.jlink["classes"][c]["supers"])
        return cls

    def emit_static(self, e, env, fid):
        cls, meth, args = e.get("class"), e.get("method"), e.get("args", [])
        key = (cls, meth)
        if self.jlink is not None and e.get("sig") and f"{cls}|{e['sig']}" in self.jlink["ids"]:
            # a static method of the Java translation
            binds, names = self.bind_args(args, env, fid)
            mid = self.jlink["ids"][f"{cls}|{e['sig']}"]
            return do_block(binds + [f"call (Value.closure {mid} []) [{', '.join(names)}]"])
        if key == ("clojure.lang.RT", "get") and len(args) == 3:
            binds, names = self.bind_args(args, env, fid)
            return do_block(binds + [f"Clj.getOrM call {names[0]} {names[1]} {names[2]}"])
        if key == ("clojure.lang.Numbers", "minus") and len(args) == 1:
            binds, names = self.bind_args(args, env, fid)
            return do_block(binds + [f"liftRun (Clj.minus (Value.long 0) {names[0]})"])
        if key == ("clojure.lang.RT", "nth") and len(args) == 3:
            binds, names = self.bind_args(args, env, fid)
            return do_block(binds + [f"Clj.nthOrM call {names[0]} {names[1]} {names[2]}"])
        if key == ("clojure.lang.Numbers", "unchecked_minus") and len(args) == 1:
            binds, names = self.bind_args(args, env, fid)
            return do_block(binds + [f"liftRun (Clj.uncheckedNegV {names[0]})"])
        if meth == "create" and cls in self.types and len(args) == 1 and self.is_record(cls):
            # map->R: R/create (defrecord's static factory)
            binds, names = self.bind_args(args, env, fid)
            return do_block(binds + [f"liftRun (Clj.recordCreate {lq(cls)} [{', '.join(lq(f) for f in self.user_fields(cls))}] {names[0]})"])
        if key in STATIC_EFF:
            fn, arity = STATIC_EFF[key]
            if len(args) != arity:
                raise Unsupported(f"line {e.get('line')}: {cls}/{meth} arity {len(args)} != {arity}")
            binds, names = self.bind_args(args, env, fid)
            return do_block(binds + [f"{fn} {' '.join(names)}"])
        if key + (len(args),) in STATIC_M_ARITY:
            binds, names = self.bind_args(args, env, fid)
            return do_block(binds + [f"{STATIC_M_ARITY[key + (len(args),)]} {' '.join(names)}"])
        if key in STATIC_M:
            fn, arity = STATIC_M[key]
            if len(args) != arity:
                raise Unsupported(f"line {e.get('line')}: {cls}/{meth} arity {len(args)} != {arity}")
            binds, names = self.bind_args(args, env, fid)
            return do_block(binds + [f"{fn} {' '.join(names)}"])
        if key == ("clojure.lang.Repeat", "create") and len(args) == 2:
            binds, names = self.bind_args(args, env, fid)
            return do_block(binds + [f"liftRun (Clj.repeatN {names[0]} {names[1]})"])
        if key in (("clojure.lang.LongRange", "create"), ("clojure.lang.Range", "create")):
            binds, names = self.bind_args(args, env, fid)
            return do_block(binds + [f"liftRun (Clj.rangeV [{', '.join(names)}])"])
        if key in STATIC_CALLS:
            fn, arity = STATIC_CALLS[key]
            if len(args) != arity:
                raise Unsupported(f"line {e.get('line')}: {cls}/{meth} arity {len(args)} != {arity}")
            binds, names = self.bind_args(args, env, fid)
            rb, names = realized(names)
            return do_block(binds + rb + [f"liftRun ({fn} {' '.join(names)})"])
        self.external(fid, f"static {cls}/{meth}", e.get("line"))
        binds = [f"let _ ← ({self.emit_expr(a, env, fid)})" for a in args]
        return do_block(binds + [f'liftRun (Clj.externalV "unmodeled static call: {cls}/{meth}")'])

    def emit_invoke(self, e, env, fid):
        f = unwrap_meta(e.get("f"))
        args = e.get("args", [])
        line = e.get("line")
        if is_dict(f) and f.get("op") == "var":
            name = f["name"]
            if name in self.dispatch:
                binds, names = self.bind_args(args, env, fid)
                return do_block(binds + [f"call (Value.closure {self.dispatch[name]} []) [{', '.join(names)}]"])
            if name in self.value_defs:
                binds, names = self.bind_args(args, env, fid)
                return do_block([f"let fv ← call (Value.closure {self.def_names[name]} []) []"] + binds +
                                [f"call fv [{', '.join(names)}]"])
            if name in self.def_names:
                binds, names = self.bind_args(args, env, fid)
                return do_block(binds + [self.emit_def_call(self.def_names[name], names, fid)])
            if name in CORE_M and not (name in ("clojure.core/conj", "clojure.core/get", "clojure.core/nth")
                                       and len(args) != CORE_M[name][1]):
                fn, arity = CORE_M[name]
                if len(args) != arity:
                    raise Unsupported(f"line {line}: {name} with {len(args)} args, expected {arity}")
                binds, names = self.bind_args(args, env, fid)
                return do_block(binds + [f"{fn} {' '.join(names)}"])
            if name == "clojure.core/conj" and len(args) != 2:
                # (conj) is [], (conj c) is c, (conj c x & xs) adds each in turn (core.clj 75-88)
                binds, names = self.bind_args(args, env, fid)
                if not names:
                    return "pure (Value.vec [])"
                if len(names) == 1:
                    return do_block(binds + [f"pure {names[0]}"])
                return do_block(binds + [f"liftRun ([{', '.join(names[1:])}].foldlM Clj.conjV {names[0]})"])
            if name == "clojure.core/assoc" and len(args) > 3 and len(args) % 2 == 1:
                # (assoc m k v k' v' ...): each pair in turn (core.clj 192-200)
                binds, names = self.bind_args(args, env, fid)
                pairs = ", ".join(f"({k}, {v})" for k, v in zip(names[1::2], names[2::2]))
                return do_block(binds + [f"liftRun ([{pairs}].foldlM (fun m (k, v) => Clj.assocV m k v) {names[0]})"])
            if name == "clojure.core/get" and len(args) == 3:
                binds, names = self.bind_args(args, env, fid)
                return do_block(binds + [f"Clj.getOrM call {names[0]} {names[1]} {names[2]}"])
            if name == "clojure.core/nth" and len(args) == 3:
                binds, names = self.bind_args(args, env, fid)
                return do_block(binds + [f"Clj.nthOrM call {names[0]} {names[1]} {names[2]}"])
            if name == "clojure.core/apply":
                if len(args) < 2:
                    raise Unsupported(f"line {line}: apply with {len(args)} args")
                binds, names = self.bind_args(args, env, fid)
                fixed = ", ".join(names[1:-1])
                rb, last = realized(names[-1:], coll=True)
                return do_block(binds + rb + [f"Clj.applyV call {names[0]} [{fixed}] {last[0]}"])
            if name in CORE_HOF and (len(args) in CORE_HOF[name] or name not in self.def_names):
                shapes = CORE_HOF[name]
                if len(args) not in shapes:
                    raise Unsupported(f"line {line}: {name} with {len(args)} args")
                fn = shapes[len(args)]
                binds, names = self.bind_args(args, env, fid)
                # the collection (last) realized: these kernels are eager (reduce asks a
                # deftype's own reduce first)
                rb, last = realized(names[-1:], coll=True)
                if fn in ("Clj.reduceM", "Clj.reduce2M"):
                    rb, last = [], names[-1:]
                return do_block(binds + rb + [f"{fn} call {' '.join(names[:-1] + last)}"])
            if name in CMP_CHAIN and len(args) != 2:
                binds, names = self.bind_args(args, env, fid)
                return do_block(binds + [f"liftRun (Clj.cmpChain {CMP_CHAIN[name]} [{', '.join(names)}])"])
            if name in CORE_CALLS:
                fn, arity = CORE_CALLS[name]
                if len(args) != arity:
                    raise Unsupported(f"line {line}: {name} with {len(args)} args, expected {arity}")
                binds, names = self.bind_args(args, env, fid)
                rb, names = realized(names)
                return do_block(binds + rb + [f"liftRun ({fn} {' '.join(names)})"])
            if name in RUN_LIST:
                binds, names = self.bind_args(args, env, fid)
                rb, names = realized(names)
                return do_block(binds + rb + [f"liftRun ({RUN_LIST[name]} [{', '.join(names)}])"])
            if name in ASYNC_FIXED:
                fn, arity = ASYNC_FIXED[name]
                if len(args) != arity:
                    raise Unsupported(f"line {line}: {name} with {len(args)} args, expected {arity}")
                binds, names = self.bind_args(args, env, fid)
                return do_block(binds + [f"{fn} {' '.join(names)}"])
            if name in ASYNC_LIST:
                binds, names = self.bind_args(args, env, fid)
                return do_block(binds + [f"{ASYNC_LIST[name]} [{', '.join(names)}]"])
            if name in ASYNC_BUFFERS:
                if len(args) != 1:
                    raise Unsupported(f"line {line}: {name} with {len(args)} args")
                binds, names = self.bind_args(args, env, fid)
                return do_block(binds + [f"liftRun (Clj.bufferV {lq(ASYNC_BUFFERS[name])} {names[0]})"])
            if name == "clojure.core.async/promise-buffer":
                return 'pure (Value.jobj "clojure.core.async.impl.buffers.PromiseBuffer" [])'
            if name in ("clojure.core.async/<!", "clojure.core.async/>!", "clojure.core.async/alts!"):
                op = name.split("/")[1]
                if fid not in self.go_fns:
                    return f'liftRun (.error (.thrown (Clj.exceptionV "java.lang.AssertionError" (.str "Assert failed: {op} used not in (go ...) block"))))'
                binds, names = self.bind_args(args, env, fid)
                if op == "<!":
                    if len(args) != 1:
                        raise Unsupported(f"line {line}: <! with {len(args)} args")
                    return do_block(binds + [f"Clj.parkTakeV {names[0]}"])
                if op == ">!":
                    if len(args) != 2:
                        raise Unsupported(f"line {line}: >! with {len(args)} args")
                    return do_block(binds + [f"Clj.parkPutV {names[0]} {names[1]}"])
                return do_block(binds + [f"Clj.parkAltsV {names[0]} [{', '.join(names[1:])}]"])
            if name == "clojure.core.async/alts!!":
                if len(args) < 1:
                    raise Unsupported(f"line {line}: alts!! with no args")
                binds, names = self.bind_args(args, env, fid)
                return do_block(binds + [f"Clj.altsV {names[0]} [{', '.join(names[1:])}]"])
            if name in CORE_EFF_HOF:
                if len(args) < 2:
                    raise Unsupported(f"line {line}: {name} with {len(args)} args")
                binds, names = self.bind_args(args, env, fid)
                fuel = " 1000" if name == "clojure.core/swap!" else ""
                return do_block(binds + [f"{CORE_EFF_HOF[name]} call {names[0]} {names[1]} [{', '.join(names[2:])}]{fuel}"])
            if name in CORE_EFF:
                fn, arity = CORE_EFF[name]
                if len(args) != arity:
                    raise Unsupported(f"line {line}: {name} with {len(args)} args, expected {arity}")
                binds, names = self.bind_args(args, env, fid)
                return do_block(binds + [f"{fn} {' '.join(names)}".rstrip()])
            if name in self.def_names:
                binds, names = self.bind_args(args, env, fid)
                return do_block(binds + [self.emit_def_call(self.def_names[name], names, fid)])
            self.external(fid, f"call {name}", line)
            return f'liftRun (Clj.externalV "unmodeled call: {name}")'
        if is_dict(f) and f.get("op") == "fn":
            target = self.fn_ids[id(f)]
            caps = []
            for c in self.captures.get(target, []):
                if c not in env:
                    raise Unsupported(f"line {line}: captured local {c} is not in scope")
                caps.append(env[c])
            binds, names = self.bind_args(args, env, fid)
            return do_block(binds + [f"fn_{target} call [{', '.join(caps)}] [{', '.join(names)}]"])
        # A dynamic callee: apply the function value.
        binds = [f"let f ← ({self.emit_expr(f, env, fid)})"]
        abinds, names = self.bind_args(args, env, fid)
        return do_block(binds + abinds + [f"call f [{', '.join(names)}]"])

    def field_name(self, f):
        """A field as the types of these files name it: the compiler gives the JVM's (munged)
        name, `next_task_id` for `next-task-id`."""
        if not hasattr(self, "_munged"):
            self._munged = {}
            for t in self.types.values():
                for fl in t.get("fields", []):
                    self._munged.setdefault(munge(fl["sym"]), fl["sym"])
        if any(f == fl["sym"] for t in self.types.values() for fl in t.get("fields", [])):
            return f
        return self._munged.get(f, f)

    def method_not_field(self, e):
        """A no-arg `(.m x)` the compiler resolved to a method (not a deftype's or record's
        field): a method of a class that is not one of this file's types."""
        return e.get("class") not in self.types

    def is_record(self, cls):
        return any(f["sym"] == "__extmap" for f in self.types[cls].get("fields", []))

    def user_fields(self, cls):
        return [f["sym"] for f in self.types[cls].get("fields", []) if not f["sym"].startswith("__")]

    def emit_new(self, e, env, fid):
        if self.jlink is not None and e.get("params") is not None:
            key = f"{e['class']}|<new>({','.join(e['params'])})"
            if key in self.jlink["ids"]:
                binds, names = self.bind_args(e.get("args", []), env, fid)
                return do_block(binds + [f"call (Value.closure {self.jlink['ids'][key]} []) [{', '.join(names)}]"])
        return self.emit_new_clj(e, env, fid)

    def emit_new_clj(self, e, env, fid):
        """`(C. args)`: a deftype or defrecord of this file, or an exception class."""
        cls, args = e["class"], e.get("args", [])
        binds, names = self.bind_args(args, env, fid)
        params = tuple(e["params"]) if e.get("params") is not None else None
        if (cls, params) in NEW_M:
            return do_block(binds + [f"{NEW_M[(cls, params)]} {' '.join(names)}".rstrip()])
        if (cls, params) in HEAP_NEW_CTOR:
            fs = ", ".join(f"({lq(f)}, {n})" for f, n in zip(HEAP_NEW_CTOR[(cls, params)], names))
            return do_block(binds + [f"Clj.newObj {lq(cls)} [{fs}]"])
        if cls in HEAP_NEW and len(names) == len(HEAP_NEW[cls]):
            fs = ", ".join(f"({lq(f)}, {n})" for f, n in zip(HEAP_NEW[cls], names))
            return do_block(binds + [f"Clj.newObj {lq(cls)} [{fs}]"])
        if cls == "clojure.lang.LazySeq" and len(names) == 1:
            return do_block(binds + [f"Clj.lazySeq {names[0]}"])
        if cls in self.types:
            t = self.types[cls]
            fields = [f["sym"] for f in t.get("fields", [])]
            if self.is_record(cls):
                user = self.user_fields(cls)
                vals = dict(zip(user, names))
                if len(names) >= len(user) + 2:
                    vals["__meta"], vals["__extmap"] = names[len(user)], names[len(user) + 1]
                elif len(names) != len(user):
                    raise Unsupported(f"new {cls} with {len(names)} args")
                kept = user + ["__meta", "__extmap"]
                fs = ", ".join(f"({lq(f)}, {vals.get(f, 'Value.nil')})" for f in kept)
            else:
                # a deftype's instance: a heap object (identity, mutable fields, a monitor)
                if len(names) != len(fields):
                    raise Unsupported(f"new {cls} with {len(names)} args")
                fs = ", ".join(f"({lq(f)}, {n})" for f, n in zip(fields, names))
                return do_block(binds + [f"Clj.newTypeObj {lq(cls)} [{fs}]"])
            return do_block(binds + [f"pure (Value.jobj {lq(cls)} [{fs}])"])
        if cls in EXCEPTION_CLASSES:
            if len(names) == 0:
                return do_block(binds + [f"pure (Clj.exceptionV {lq(cls)} Value.nil)"])
            if len(names) == 1:
                return do_block(binds + [f"pure (Clj.exceptionV {lq(cls)} {names[0]})"])
            if len(names) == 2:
                return do_block(binds + [f"pure (Value.jobj {lq(cls)} [(\"message\", {names[0]}), (\"data\", Value.nil), (\"cause\", {names[1]})])"])
        self.external(fid, f"new {cls}", None)
        return f'liftRun (Clj.externalV {lq("unmodeled new " + cls)})'

    def emit_reify(self, e, env, fid):
        """A reify: an object holding its methods' closures (each closes over what it uses)."""
        stmts, entries = [], []
        for i, m in enumerate(e.get("fns", [])):
            stmts.append(f"let m{i} ← ({self.emit_expr(m['fn'], env, fid)})")
            entries.append(f"(Value.str {lq(m['key'])}, m{i})")
        cls = re.sub(r"__\d+", "", e["class"])
        stmts.append(f"pure (Value.jobj {lq(cls)} [(\"__reify\", Value.mapv [{', '.join(entries)}])])")
        return do_block(stmts)

    def emit_const(self, e, env, fid):
        t = e.get("type")
        if t == "namespace":
            return f"pure (Value.jobj \"clojure.lang.Namespace\" [(\"name\", Value.sym {lq(e['v'])})])"
        if t == "class":
            return f"pure (Value.jobj \"java.lang.Class\" [(\"name\", Value.str {lq(e['v'])})])"
        if t == "nil":
            return "pure Value.nil"
        if t == "bool":
            return f"pure (Value.bool {str(e['v']).lower()})"
        if t == "long":
            v = e['v']
            return f"pure (Value.long {v})" if v >= 0 else f"pure (Value.long ({v}))"
        if t == "double":
            return f"pure (Value.double {e['v']})"
        if t == "string":
            return f"pure (Value.str {lq(e['v'])})"
        if t == "keyword":
            return f"pure (Value.kw {lq(e['v'])})"
        if t == "symbol":
            return f"pure (Value.sym {lq(e['v'])})"
        if t == "empty":
            cls = e.get("class", "")
            if "PersistentVector" in cls:
                return "pure (Value.vec [])"
            if "PersistentList" in cls or "EmptyList" in cls:
                return "pure (Value.lst [])"
            if "PersistentHashSet" in cls or "PersistentTreeSet" in cls:
                return "pure (Value.setv [])"
            if "PersistentArrayMap" in cls or "PersistentHashMap" in cls or "PersistentTreeMap" in cls:
                return "pure (Value.mapv [])"
            raise Unsupported(f"empty collection class {cls}")
        if t in ("vector", "list", "set"):
            elems = e.get("args", [])
            binds, names = self.bind_args(elems, env, fid)
            ctor = {"vector": "Value.vec", "list": "Value.lst", "set": "Value.setv"}[t]
            return do_block(binds + [f"pure ({ctor} [{', '.join(names)}])"])
        if t == "map-expr":
            args = e.get("args", [])
            if len(args) % 2 != 0:
                raise Unsupported("map with odd number of forms")
            binds, names = self.bind_args(args, env, fid)
            pairs = ", ".join(f"({names[i]}, {names[i+1]})" for i in range(0, len(names), 2))
            return do_block(binds + [f"pure (Value.mapv [{pairs}])"])
        if t == "map":
            entries = e.get("entries", [])
            binds = []
            pairs = []
            for i, en in enumerate(entries):
                k, v = f"k{i}", f"v{i}"
                binds.append(f"let {k} ← ({self.emit_expr(en['k'], env, fid)})")
                binds.append(f"let {v} ← ({self.emit_expr(en['v'], env, fid)})")
                pairs.append(f"({k}, {v})")
            return do_block(binds + [f"pure (Value.mapv [{', '.join(pairs)}])"])
        raise Unsupported(f"line {e.get('line')}: unsupported constant {t}")

    def has_direct_recur(self, e, in_loop=False):
        if isinstance(e, list):
            return any(self.has_direct_recur(x, in_loop) for x in e)
        if not is_dict(e):
            return False
        op = e.get("op")
        if op == "recur":
            return not in_loop
        if op == "loop":
            return any(self.has_direct_recur(init["init"], in_loop) for init in e.get("inits", []))
        if op == "fn":
            return False
        return any(self.has_direct_recur(v, in_loop) for k, v in e.items()
                   if k not in ("line", "column", "sym", "name", "tag", "file", "op"))

    def emit_method_body(self, fid, k, m, params, env):
        if self.has_direct_recur(m["body"]):
            loop_name = f"fn_{fid}_m{k}_loop"
            self.recur_stack.append({"name": loop_name, "fuel": "nfuel", "params": params})
            try:
                body = self.emit_expr(m["body"], env, fid)
            finally:
                self.recur_stack.pop()
            pdecl = " ".join(f"(x{p} : Value)" for p in params)
            pnames = " ".join(f"x{p}" for p in params)
            rec = [f"let rec {loop_name} (fuel : Nat) {pdecl} : M Value :=",
                   "  match fuel with",
                   "  | 0 => .error .fuel",
                   "  | nfuel + 1 =>"]
            rec.extend(indent_block(body, 6))
            rec.append(f"{loop_name} 1000000 {pnames}".rstrip())
            return "\n".join(rec)
        return self.emit_expr(m["body"], env, fid)

    def emit_dispatch(self, item):
        name = item["dispatch"]
        info = self.protocol_vars[name]
        impls = ", ".join(f"({lq(c)}, Value.closure {f} [])" for c, f in self.impls.get(name, []))
        return "\n".join([
            f"/-- `{name}`: protocol `{info['protocol']}`'s method, dispatched on its first argument. -/",
            f"def fn_{item['id']} (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=",
            (f"  Clj.protoDispatchWith chainJ call {lq(info['protocol'])} {lq(info['on'])} {lq(info['method'])} [{impls}] args"
             if self.jlink is not None else
             f"  Clj.protoDispatchWith chainT call {lq(info['protocol'])} {lq(info['on'])} {lq(info['method'])} [{impls}] args")])

    def emit_fn(self, item):
        if item.get("dispatch"):
            return self.emit_dispatch(item)
        fid, fn, def_name = item["id"], item["fn"], item["def"]
        label = def_name or self.fn_label(fn, fid)
        cap = self.captures.get(fid, [])
        fixed = list(enumerate(self.methods(fn)))
        lines = []
        for k, m in fixed:
            rest = m.get("rest")
            params = m["req"] + ([rest] if rest is not None else [])
            env = {p: f"x{p}" for p in params}
            for j, c in enumerate(cap):
                env[c] = f"c{c}"
            if m.get("self") is not None:
                env[m["self"]] = f"x{m['self']}"
            try:
                body = self.emit_method_body(fid, k, m, params, env)
            except Unsupported as err:
                # one method that cannot be translated fails when called, not the namespace
                self.external(fid, f"unsupported: {err}", None)
                body = f'liftRun (Clj.externalV {lq("unsupported: " + str(err))})'
            lines.append(f"def fn_{fid}_m{k} (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do")
            for i, p in enumerate(m["req"]):
                lines.append(f"  let x{p} := args.getD {i} Value.nil")
            if rest is not None:
                # the rest args as a seq, nil when there are none
                n = len(m["req"])
                lines.append(f"  let x{rest} := if args.length > {n} then Value.lst (args.drop {n}) else Value.nil")
            for j, c in enumerate(cap):
                lines.append(f"  let c{c} := env.getD {j} Value.nil")
            if m.get("self") is not None:
                # the fn's own name: this closure, with its env
                lines.append(f"  let x{m['self']} := Value.closure {fid} env")
            lines.extend(indent_block(body, 2))
            lines.append("")
        lines.append(f"def fn_{fid} (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=")
        lines.append("  match args.length with")
        variadic = None
        for k, m in fixed:
            if m.get("rest") is None:
                lines.append(f"  | {len(m['req'])} => fn_{fid}_m{k} call env args")
            else:
                variadic = (k, len(m["req"]))
        if variadic is not None:
            k, n = variadic
            lines.append(f"  | _ => if args.length ≥ {n} then fn_{fid}_m{k} call env args")
            lines.append(f'    else .error (.arity {lq(label)} args.length)')
        else:
            lines.append(f'  | _ => .error (.arity {lq(label)} args.length)')
        return "\n".join(lines)

    def emit_apply_generated(self, ids):
        lines = ["def applyGenerated (call : Value → List Value → M Value) (id : Nat) (env : List Value) (args : List Value) : Option (M Value) :="]
        lines.append("  match id with")
        for fid in ids:
            lines.append(f"  | {fid} => some (fn_{fid} call env args)")
        lines.append("  | _ => none")
        return "\n".join(lines)

    def emit_call(self):
        if self.jlink is not None:
            jm = self.jlink["module"]
            jbase = min(self.jlink["ids"].values()) if self.jlink["ids"] else 10 ** 9
            return f"""def call (fuel : Nat) (f : Value) (args : List Value) : M Value :=
  match fuel with
  | 0 => .error .fuel
  | n + 1 =>
    match f with
    | .closure id env =>
        -- a deftype's supertypes and methods for the runtime (95, 96), the runtime's (below
        -- 97), Java's calls on Clojure's objects (97), the Java translation's (98, 99 and from
        -- {jbase}), this one's
        if id == 95 then pure (typeSupersV args)
        else if id == 96 then pure (typeMethodV env args)
        else if id < 97 then
          match Clj.applyCore (call n) id (env ++ args) with
          | some r => r
          | none => .error (.external s!"no runtime function with id {{id}}")
        else if id == 97 then foreign (call n) args
        else if id == 98 || id == 99 || id ≥ {jbase} then
          match {jm}.applyGenerated (call n) id env args with
          | some r => r
          | none => .error (.external s!"no Java function with id {{id}}")
        else
          match applyGenerated (call n) id env args with
          | some r => r
          | none => .error (.external s!"no generated function with id {{id}}")
    | f@(.jobj c [("@", _), ("type", _)]) =>
        -- a deftype's instance as a fn: its IFn invoke
        match cljMethod c "invoke" args.length with
        | some i => call n (.closure i []) (f :: args)
        | none => .error (.type "apply on a non-function")
    | f =>
        match Clj.applyValue f args with
        | some r => r
        | none => .error (.type "apply on a non-function")"""
        return """def call (fuel : Nat) (f : Value) (args : List Value) : M Value :=
  match fuel with
  | 0 => .error .fuel
  | n + 1 =>
    match f with
    | .closure id env =>
        -- a deftype's supertypes and methods for the runtime (95, 96), Java-style calls on
        -- Clojure's objects (97, 99), the runtime's, this one's
        if id == 95 then pure (typeSupersV args)
        else if id == 96 then pure (typeMethodV env args)
        else if id == 97 || id == 99 then foreign (call n) args
        else
        match Clj.applyCore (call n) id (env ++ args) with
        | some r => r
        | none =>
            match applyGenerated (call n) id env args with
            | some r => r
            | none => .error (.external s!"no generated function with id {id}")
    | f@(.jobj c [("@", _), ("type", _)]) =>
        -- a deftype's instance as a fn: its IFn invoke
        match cljMethod c "invoke" args.length with
        | some i => call n (.closure i []) (f :: args)
        | none => .error (.type "apply on a non-function")
    | f =>
        match Clj.applyValue f args with
        | some r => r
        | none => .error (.type "apply on a non-function")"""

    def emit_type_tables(self):
        """Each deftype's supertypes (the analyzer's), the protocol chain over them, and the
        answers to the runtime's questions about a deftype's instance (ids 95, 96)."""
        lines = ["/-- Each deftype's class: its interfaces, transitively, and `Object` (the analyzer's). -/",
                 "def typeSupers (cls : String) : Option (List String) :=",
                 "  match cls with"]
        for cls, t in sorted(self.types.items()):
            if self.is_record(cls):
                continue
            sups = ", ".join(lq(x) for x in t.get("supers", ["java.lang.Object"]))
            lines.append(f"  | {lq(cls)} => some [{sups}]")
        lines.append("  | _ => none")
        lines.append("")
        lines.append("""/-- A value's classes, most specific first, for protocol dispatch (`find-protocol-impl`):
a deftype's instance's class, then its interfaces, then `Object`; else the runtime's. -/
def chainT (x : Value) : List String :=
  match x with
  | .jobj c [("@", _), ("type", _)] =>
    match typeSupers c with
    | some ss => c :: (ss.filter (· != "java.lang.Object")) ++ ["java.lang.Object"]
    | none => Clj.classChain x
  | _ => Clj.classChain x

/-- Id 95: a deftype's instance's supertypes, `nil` for another value. -/
def typeSupersV (args : List Value) : Value :=
  match args with
  | [.jobj c [("@", _), ("type", _)]] =>
    match typeSupers c with
    | some ss => .vec (ss.map .str)
    | none => .nil
  | _ => .nil
""")
        return "\n".join(lines)

    def emit_foreign(self):
        """Java's calls on Clojure's objects (`foreign`, id 97): a fn as `IFn`, `Runnable`,
        `Callable` or `Comparator` (AFunction.compare), a reify's or a deftype's method by name,
        else the JDK's."""
        lines = ["/-- A deftype's method by class, name and arity (after `this`). -/",
                 "def cljMethod (cls name : String) (arity : Nat) : Option Nat :=",
                 "  match cls, name, arity with"]
        for (cls, mname, n), fid in sorted(self.iface_methods.items()):
            lines.append(f"  | {lq(cls)}, {lq(mname)}, {n} => some {fid}")
        lines.append("  | _, _, _ => none")
        lines.append("")
        lines.append("""/-- Id 96: a deftype's instance's method by name and arity, `nil` if it has none. -/
def typeMethodV (env args : List Value) : Value :=
  match env, args with
  | [.str name, .long n], [.jobj c [("@", _), ("type", _)]] =>
    match cljMethod c name n.toNat with
    | some i => .closure i []
    | none => .nil
  | _, _ => .nil
""")
        lines.append("""/-- Java's call of `owner.sig` on a value the Java translation did not make. -/
def foreign (call : Value → List Value → M Value) (args : List Value) : M Value :=
  match args with
  | recv :: .str owner :: .str sig :: rest =>
    let name := (Java.sigShape sig).1
    match recv with
    | .closure _ _ =>
      if name == "compare" then do
        -- AFunction.compare: a boolean answer is "less than"; else a number's int value
        match ← call recv rest with
        | .bool true => pure (.long (-1))
        | .bool false =>
          match rest with
          | [a, b] => do
            match ← call recv [b, a] with
            | .bool true => pure (.long 1)
            | _ => pure (.long 0)
          | _ => pure (.long 0)
        | v => pure (Java.convert "int" v)
      else match Clj.cljInterop call recv name rest with
        | some r => r
        | none => Jdk.invoke call recv owner sig rest
    | .jobj c fs =>
      match fs.lookup "__reify" with
      | some (.mapv ms) =>
        match ms.find? (fun (k, _) => match k with
            | .str k' => k' == owner ++ "/" ++ name || k'.endsWith ("/" ++ name)
            | _ => false) with
        | some (_, f) => call f (recv :: rest)
        | none => Jdk.invoke call recv owner sig rest
      | _ =>
        match cljMethod c name rest.length with
        | some i => call (Value.closure i []) (recv :: rest)
        | none =>
          if owner != "java.lang.Object" && ((typeSupers c).getD []).contains owner then
            -- a deftype compiles no body for an interface method it does not define
            .error (.thrown (Clj.exceptionV "java.lang.AbstractMethodError"
              (.str s!"{c}.{name} is abstract")))
          else
          match Clj.cljInterop call recv name rest with
          | some r => r
          | none => Jdk.invoke call recv owner sig rest
    | _ =>
      match Clj.cljInterop call recv name rest with
      | some r => r
      | none => Jdk.invoke call recv owner sig rest
  | _ => .error (.unsupported "foreign call")""")
        return "\n".join(lines)

    def emit_leigen(self, order):
        lines = ["import Clj", "", "set_option linter.unusedVariables false", "", f"namespace {self.ns}", "", "open Clj", ""]
        lines.append(self.emit_type_tables())
        if self.jlink is not None:
            lines[0:1] = ["import Clj", f"import {self.jlink['module']}"]
            lines.append(f"""/-- A value's classes, most specific first, for protocol dispatch: a deftype's instance's
(`chainT`), a translated Java object's supertypes (its class, then its superclasses and
interfaces, breadth first), else the runtime's. -/
def chainJ (x : Value) : List String :=
  if (match x with | .jobj _ [("@", _), ("type", _)] => true | _ => false) then chainT x
  else if Clj.isJavaObject x then
    ({self.jlink['module']}.allSupers (Java.classOf x)).filter (· != "java.lang.Object") ++ ["java.lang.Object"]
  else Clj.classChain x
""")
        self.emit_pos = {fid: i for i, fid in enumerate(order)}
        for fid in order:
            item = next(f for f in self.fns if f["id"] == fid)
            lines.append(self.emit_fn(item))
            lines.append("")
        lines.append(self.emit_apply_generated(order))
        lines.append("")
        lines.append(self.emit_foreign())
        lines.append("")
        lines.append(self.emit_call())
        lines.append("")
        names = ", ".join(f"({lq(n)}, {i})" for n, i in sorted({**self.def_names, **self.dispatch}.items()))
        lines.append(f"def defNames : List (String × Nat) := [{names}]")
        lines.append("")
        lines.append("def lookup (name : String) : Option Nat :=")
        lines.append("  (defNames.find? (fun (n, _) => n == name)).map (fun (_, id) => id)")
        lines.append("")
        lines.append(f"end {self.ns}")
        return safe_comments("\n".join(lines)) + "\n"

    def coverage(self, order):
        entries = []
        for d in self.def_meta:
            ext = self.externals.get(d["fn"], [])
            entries.append({**d, "file": source_path(d.get("file")), "translated": True,
                            "externals": ext})
        return {"files": [source_path(ir.get("file")) for ir in self.irs], "defs": entries}


def safe_comments(text):
    """Doc comments with no `/-` inside (Lean nests comments: `/-` in a name like `->entry`
    would open one)."""
    out, inside = [], False
    for line in text.split("\n"):
        if not inside and line.startswith("/--"):
            body = line[3:].replace("/-", "/ -")
            line = "/--" + body
            inside = not line.rstrip().endswith("-/")
        elif inside:
            end = line.rstrip().endswith("-/")
            core = line[:-2].replace("/-", "/ -") + line[-2:] if end else line.replace("/-", "/ -")
            line = core
            inside = not end
        out.append(line)
    return "\n".join(out)


def source_path(f):
    """A source file as the coverage names it: a library checked out anywhere (an absolute path)
    from its `src/` on, so that the file regenerates the same on any machine."""
    if isinstance(f, str) and os.path.isabs(f) and "/src/" in f:
        return f[f.rindex("/src/") + 1:]
    return f


def indent_block(s, n):
    pad = " " * n
    return [pad + line for line in s.splitlines()]


MUNGE = {"-": "_", ":": "_COLON_", "+": "_PLUS_", ">": "_GT_", "<": "_LT_", "=": "_EQ_",
         "~": "_TILDE_", "!": "_BANG_", "@": "_CIRCA_", "#": "_SHARP_", "'": "_SINGLEQUOTE_",
         '"': "_DOUBLEQUOTE_", "%": "_PERCENT_", "^": "_CARET_", "&": "_AMPERSAND_",
         "*": "_STAR_", "|": "_BAR_", "{": "_LBRACE_", "}": "_RBRACE_", "[": "_LBRACK_",
         "]": "_RBRACK_", "/": "_SLASH_", "\\": "_BSLASH_", "?": "_QMARK_"}


def munge(name):
    """Compiler.munge: a Clojure name as the JVM's."""
    return "".join(MUNGE.get(c, c) for c in name)


def mutable_fields(e, mutable, this_id):
    """`e` with each mutable field's local (`mutable`: id -> name) read from `this` (`(.f this)`)
    where it is used; `(set! f v)` then writes the instance."""
    if isinstance(e, list):
        return [mutable_fields(x, mutable, this_id) for x in e]
    if not is_dict(e):
        return e
    if e.get("op") == "local" and e.get("id") in mutable:
        return {"op": "field", "field": mutable[e["id"]],
                "target": {"op": "local", "id": this_id, "sym": "this"}}
    return {k: mutable_fields(v, mutable, this_id) for k, v in e.items()}


def realized(names, coll=False):
    """Binds for `names` realized (a lazy seq's spine as a list), for a kernel that takes a whole
    collection; with `coll`, the collection a kernel walks (a deftype's or a translated Java
    object's elements too)."""
    binds, out = [], []
    fn = "Clj.realizeColl" if coll else "Clj.realize"
    for n in names:
        binds.append(f"let {n}r ← {fn} call {n}")
        out.append(f"{n}r")
    return binds, out


def do_block(stmts):
    """A Lean `do` block from unindented statement strings; the last is the result."""
    out = ["do"]
    for stmt in stmts:
        out.extend(indent_block(stmt, 2))
    return "\n".join(out)


def all_fns(e):
    if isinstance(e, list):
        for x in e:
            yield from all_fns(x)
        return
    if not is_dict(e):
        return
    if e.get("op") == "fn":
        yield e
    for k, v in e.items():
        if k in ("meta",):
            continue
        yield from all_fns(v)


# ---------------------------------------------------------------- EDN subset

class Edn:
    def __init__(self, s):
        self.s, self.i = s, 0

    def ws(self):
        while self.i < len(self.s) and (self.s[self.i].isspace() or self.s[self.i] == ","):
            self.i += 1

    def peek(self):
        self.ws()
        if self.i >= len(self.s):
            raise ValueError("unexpected EOF")
        return self.s[self.i]

    def val(self):
        c = self.peek()
        if c == "[":
            return self.vec()
        if c == "#":
            self.i += 1
            if self.peek() == "{":
                return ("set", self.set_lit())
            raise ValueError("only #{...} is supported after #")
        if c == "{":
            return ("map", self.map_lit())
        if c == '"':
            return self.string()
        if c == ":":
            self.i += 1
            return ("kw", self.symbol())
        if c == "-" or c.isdigit():
            return self.number()
        sym = self.symbol()
        if sym == "nil":
            return None
        if sym == "true":
            return True
        if sym == "false":
            return False
        return ("sym", sym)

    def vec(self):
        assert self.peek() == "["
        self.i += 1
        out = []
        while True:
            if self.peek() == "]":
                self.i += 1
                return out
            out.append(self.val())

    def set_lit(self):
        assert self.peek() == "{"
        self.i += 1
        out = []
        while self.peek() != "}":
            out.append(self.val())
        self.i += 1
        return out

    def map_lit(self):
        assert self.peek() == "{"
        self.i += 1
        out = []
        while self.peek() != "}":
            k = self.val()
            v = self.val()
            out.append((k, v))
        self.i += 1
        return out

    def string(self):
        assert self.peek() == '"'
        self.i += 1
        out = []
        while self.s[self.i] != '"':
            if self.s[self.i] == "\\":
                self.i += 1
                esc = self.s[self.i]
                out.append({"n": "\n", "t": "\t", "r": "\r", '"': '"', "\\": "\\"}.get(esc, esc))
            else:
                out.append(self.s[self.i])
            self.i += 1
        self.i += 1
        return "".join(out)

    def symbol(self):
        start = self.i
        while self.i < len(self.s) and not (self.s[self.i].isspace() or self.s[self.i] in ",[]{}()"):
            self.i += 1
        return self.s[start:self.i]

    def number(self):
        start = self.i
        if self.s[self.i] == "-":
            self.i += 1
        while self.i < len(self.s) and self.s[self.i].isdigit():
            self.i += 1
        return int(self.s[start:self.i])


def read_cases(path):
    with open(path) as f:
        data = Edn(f.read()).val()
    out = []
    for case in data:
        # [name args], or [name args opts]: the opts are the JVM side's (trials, timeout)
        if not (isinstance(case, list) and len(case) in (2, 3) and isinstance(case[0], str)):
            raise ValueError(f"bad case {case!r}; expected [\"ns/fn\" [args...]]")
        case = case[:2]
        out.append((case[0], case[1]))
    return out


def lean_value(v):
    if v is None:
        return "Value.nil"
    if isinstance(v, bool):
        return "Value.bool true" if v else "Value.bool false"
    if isinstance(v, int):
        return f"Value.long ({v})" if v < 0 else f"Value.long {v}"
    if isinstance(v, str):
        return f"Value.str {lq(v)}"
    if isinstance(v, list):
        return "Value.vec [" + ", ".join(lean_value(x) for x in v) + "]"
    if isinstance(v, tuple) and v[0] == "kw":
        return f"Value.kw {lq(v[1])}"
    if isinstance(v, tuple) and v[0] == "sym":
        return f"Value.sym {lq(v[1])}"
    if isinstance(v, tuple) and v[0] == "set":
        return "Value.setv [" + ", ".join(lean_value(x) for x in v[1]) + "]"
    if isinstance(v, tuple) and v[0] == "map":
        return "Value.mapv [" + ", ".join(
            f"({lean_value(k)}, {lean_value(vv)})" for k, vv in v[1]) + "]"
    raise ValueError(f"can't lower case value {v!r}")


def emit_main(cases, name=""):
    ns = "Gen" + name
    lines = [f"import {ns}", "import Clj.Render", "", "open Clj", ""]
    lines.append("def cases : List (String × List Value) := [")
    for i, (name, args) in enumerate(cases):
        comma = "," if i + 1 < len(cases) else ""
        lines.append(f"  ({lq(name)}, [{', '.join(lean_value(a) for a in args)}]){comma}")
    lines.append("]")
    lines.append("")
    lines.append("def main : IO Unit := do")
    lines.append("  for (name, args) in cases do")
    lines.append(f"    match {ns}.lookup name with")
    lines.append("    | some id =>")
    lines.append(f"        let call := {ns}.call 1000000")
    lines.append("        match (do let v ← call (Value.closure id []) args; Clj.realizeDeep call 100000 v).toExcept with")
    lines.append('        | .ok v => IO.println s!"{name} => {render v}"')
    lines.append('        | .error e => IO.println s!"{name} => ERROR {repr e}"')
    lines.append('    | none => IO.println s!"{name} => ERROR unknown function"')
    return "\n".join(lines) + "\n"


def emit_main_solo(cases, name=""):
    """The cases run on one thread, its effects (the heap: translated Java objects, lazy seqs)
    answered as the world answers them (`Java.runSolo`)."""
    ns = "Gen" + name
    lines = [f"import {ns}", "import Clj.Render", "", "open Clj", ""]
    lines.append("def cases : List (String × List Value) := [")
    for i, (cname, args) in enumerate(cases):
        comma = "," if i + 1 < len(cases) else ""
        lines.append(f"  ({lq(cname)}, [{', '.join(lean_value(a) for a in args)}]){comma}")
    lines.append("]")
    lines.append("")
    lines.append("def main : IO Unit := do")
    lines.append("  for (name, args) in cases do")
    lines.append(f"    match {ns}.lookup name with")
    lines.append("    | some id =>")
    lines.append(f"        let call := {ns}.call 1000000")
    lines.append("        let prog := do let v ← call (Value.closure id []) args; Clj.realizeDeep call 100000 v")
    lines.append("        match (Java.runSolo call ({ threads := [] } : W) prog 100000000).2 with")
    lines.append('        | .ok v => IO.println s!"{name} => {render v}"')
    lines.append("        | .error e =>")
    lines.append("          match e.exception with")
    lines.append('          | some (cls, _, true) => IO.println s!"{name} => ERROR {cls}"')
    lines.append('          | _ => IO.println s!"{name} => ERROR {repr e}"')
    lines.append('    | none => IO.println s!"{name} => ERROR unknown function"')
    return "\n".join(lines) + "\n"


def emit_main_conc(cases, name="", atomic_heap=False, timeouts=0):
    """The cases run in the world (Clj/Sched.lean): how each world every interleaving reaches ends."""
    ns = "Gen" + name
    lines = [f"import {ns}", "import Clj.Render", "import Clj.Sched", "", "open Clj", ""]
    lines.append("def cases : List (String × List Value) := [")
    for i, (cname, args) in enumerate(cases):
        comma = "," if i + 1 < len(cases) else ""
        lines.append(f"  ({lq(cname)}, [{', '.join(lean_value(a) for a in args)}]){comma}")
    lines.append("]")
    lines.append("")
    lines.append("def showEnd (call : Value → List Value → M Value) (w : W) : String :=")
    lines.append("  match w.mainResult with")
    lines.append("  | .ok v => render v")
    lines.append('  | .error (.unsupported "waiting") => "DEADLOCK"')
    lines.append("  | .error e => e.shown")
    lines.append("")
    lines.append("/-- `conc-model [fix] [attempts N]`: every world each case can reach; `fix` runs the STM with S1's fix and core.async with A1's, `attempts` bounds a transaction's attempts (3). -/")
    lines.append("def main (argv : List String) : IO Unit := do")
    lines.append('  let fix := argv.contains "fix"')
    lines.append('  let attempts := ((argv.dropWhile (· != "attempts")).drop 1).head?.bind String.toNat? |>.getD 3')
    lines.append("  for (name, args) in cases do")
    lines.append(f"    match {ns}.lookup name with")
    lines.append("    | some id =>")
    lines.append(f"        let call := {ns}.call 100000")
    lines.append("        let w0 := W.start (realizedFn (Value.closure id [])) args (fixCommute := fix) (maxAttempts := attempts) (fixAlts := fix)"
                 + (" (atomicHeap := true)" if atomic_heap else "")
                 + (f" (timeouts := {timeouts})" if timeouts else ""))
    lines.append("        match W.explore call 1000000 (WSet.leaf.insert w0) [w0] with")
    lines.append("        | some s =>")
    lines.append("          let ends := s.toList.filter (fun w => (w.next call).isEmpty)")
    lines.append("          let strs := (ends.map (showEnd call)).eraseDups.mergeSort (fun a b => decide (a < b) || a == b)")
    lines.append('          IO.println s!"{name} => {String.intercalate " | " strs}"')
    lines.append('          IO.eprintln s!"{name}: {s.size} worlds, {ends.length} ends"')
    lines.append('        | none => IO.println s!"{name} => CUT"')
    lines.append('    | none => IO.println s!"{name} => ERROR unknown function"')
    return "\n".join(lines) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ir", required=True, nargs="+")
    ap.add_argument("--out", required=True, help="the lean/ directory")
    ap.add_argument("--cases", required=True)
    ap.add_argument("--defs", default=None,
                    help="comma-separated ns/name list; only these top-level defs are translated")
    ap.add_argument("--name", default="", help="module suffix, e.g. Total -> GenTotal/MainTotal")
    ap.add_argument("--closure", action="store_true",
                    help="also translate the defs (in the given IR) the selected defs use and "
                         "the runtime does not model by hand, transitively")
    ap.add_argument("--atomic-heap", action="store_true",
                    help="with --conc: threads switch only at synchronization actions (W.atomicHeap)")
    ap.add_argument("--timeouts", type=int, default=0,
                    help="with --conc: how many timed waits may time out in a run (W.timeouts)")
    ap.add_argument("--conc", action="store_true",
                    help="cases run in the world, every interleaving (Clj/Sched.lean)")
    ap.add_argument("--solo", action="store_true",
                    help="cases run on one thread, the heap answered as the world does")
    ap.add_argument("--java", default=None,
                    help="a java2lean translation's link table (its --link-out): Clojure's calls of "
                         "its classes go to it, and its calls on Clojure's objects come back")
    args = ap.parse_args()

    irs = []
    for path in args.ir:
        with open(path) as f:
            irs.append(json.load(f))
    cases = read_cases(args.cases)
    only = set(args.defs.split(",")) if args.defs else None
    g = Gen(irs, cases, only, args.name)
    g.closure = args.closure
    if args.java:
        with open(args.java) as f:
            g.jlink = json.load(f)
    try:
        g.collect()
        order = g.order()
        os.makedirs(args.out, exist_ok=True)
        with open(os.path.join(args.out, f"Gen{args.name}.lean"), "w") as f:
            f.write(g.emit_leigen(order))
        with open(os.path.join(args.out, f"Main{args.name}.lean"), "w") as f:
            f.write(emit_main_conc(cases, args.name, args.atomic_heap, args.timeouts) if args.conc else
                    emit_main_solo(cases, args.name) if args.solo else emit_main(cases, args.name))
        cov = f"coverage{('-' + args.name.lower()) if args.name else ''}.json"
        with open(os.path.join(args.out, cov), "w") as f:
            json.dump(g.coverage(order), f, indent=1)
            f.write("\n")
    except Unsupported as e:
        print(f"clj2lean: unsupported: {e}", file=sys.stderr)
        return 1
    print(f"clj2lean: {len(g.def_names)} defs, {len(g.fns)} fns, {len(order)} emitted")
    return 0


if __name__ == "__main__":
    sys.exit(main())
