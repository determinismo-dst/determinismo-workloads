// The release's LLVM archives were built with Polly as a static extension, and Polly's own
// archives are not in the release; the test does not use it. A plugin that registers nothing.
#include "llvm/Plugins/PassPlugin.h"
static void registerNothing(llvm::PassBuilder &) {}
llvm::PassPluginLibraryInfo getPollyPluginInfo() {
  return {LLVM_PLUGIN_API_VERSION, "Polly", "stub", registerNothing};
}
