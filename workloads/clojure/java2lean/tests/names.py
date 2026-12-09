"""The classes of a suite's test files that have a `static String run()`, from the front end's JSON."""
import json
import os
import sys

d = json.load(open(sys.argv[1]))
mine = {os.path.basename(f)[:-5] for f in sys.argv[2:]}
print(" ".join(sorted(c["name"] for c in d["classes"]
                      if c["name"] in mine and any(m["sig"] == "run()" and m["static"] for m in c["methods"]))))
