// A reduced, separately translated copy of JITLink's one-shot fixup application for the C98
// case: one block, one call slot, one edge, one symbol, integer addresses. The slot is written
// once from the resolved symbol; marking the graph linked prevents a second application. A later
// strong definition only updates the symbol table, so the already-written slot keeps its first
// target. The lookup/fixup for the single symbol are inlined so the generated term stays small;
// the full JITLink library is compiled external.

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

extern "C" void define_later(SymTab &tab, int id, int addr) {
  if (tab.n == 1 && tab.sym.id == id) {
    tab.sym.addr = addr;
    jitlink_event(1, addr);
  }
}
