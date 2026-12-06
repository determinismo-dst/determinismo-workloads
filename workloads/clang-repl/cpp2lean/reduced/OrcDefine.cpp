// A reduced, separately translated copy of JITDylib::defineImpl (Core.cpp 1367-1425) for one
// strong definition and an empty existing symbol table. The containers are arrays; find,
// Duplicates, the override vectors, and the final symbol-table insert are the same control flow.
// link_module is declared but never called by defineImpl. It exists so the no-rebind control
// flow can be kernel-checked without reducing the whole translated Core.cpp term; GenJIT keeps
// the full source translation.

struct Symbol { int id; };
struct Flags { unsigned bits; };
struct Entry { Flags flags; unsigned state; bool materializer; };
struct KV { Symbol *first; Flags second; };
struct SymMap { KV entries[1]; int n; };
struct SymTable { Entry entries[1]; int n; };

extern "C" void link_module(void *jd, int idx);

static int isStrong(Flags f) { return (f.bits & 2) != 0; }

static int find(SymTable &t, Symbol *s) {
  for (int i = 0; i < t.n; i++)
    if (t.entries[i].flags.bits == (unsigned)s->id)
      return i;
  return t.n;
}

extern "C" int orc_define_later(SymMap *mu, SymTable *sym) {
  int duplicates = 0;
  int existing = 0, overridden = 0;
  for (int i = 0; i < mu->n; i++) {
    KV &kv = mu->entries[i];
    int idx = find(*sym, kv.first);
    if (idx != sym->n) {
      if (isStrong(kv.second)) {
        if (isStrong(sym->entries[idx].flags) || sym->entries[idx].state > 0)
          duplicates++;
        else
          existing++;
      } else {
        overridden++;
      }
    }
  }
  if (duplicates)
    return 0;
  for (int i = 0; i < overridden; i++) {
  }
  for (int i = 0; i < existing; i++) {
  }
  for (int i = 0; i < mu->n; i++) {
    KV &kv = mu->entries[i];
    Entry &e = sym->entries[i];
    e.flags = kv.second;
    e.state = 0;
    e.materializer = true;
  }
  return 1;
}
