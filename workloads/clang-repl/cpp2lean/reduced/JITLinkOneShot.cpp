// A reduced, separately translated copy of JITLink's one-shot fixup application for the C98
// case: one block, one call slot, one edge, one symbol, integer addresses. `link_graph` writes
// the slot once and marks the graph linked; `link_again` models the already-linked branch and
// returns 0 without touching the slot; `define_later` only updates the symbol table. The lookup/
// fixup for the single symbol are inlined and the branches are split so each generated function
// is small enough for the kernel. The full JITLink library is compiled external.

extern "C" void jitlink_event(int kind, int addr);

struct Symbol { int id; int addr; };
struct SymTab { Symbol sym; int n; };
struct Edge { int target; int addend; };
struct Block { int slot; Edge edge; int nedges; };
struct LinkGraph { Block block; int nblocks; int linked; };

extern "C" int link_graph(LinkGraph &g, SymTab &tab) {
  if (g.linked)
    return 0;
  g.block.slot = tab.sym.addr + g.block.edge.addend;
  g.linked = 1;
  jitlink_event(0, 0);
  return 1;
}

extern "C" int link_again(LinkGraph &g) {
  if (g.linked)
    return 0;
  return 1;
}

extern "C" void define_later(SymTab &tab, int addr) {
  tab.sym.addr = addr;
  jitlink_event(1, addr);
}
