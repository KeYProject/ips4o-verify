# Scripted-proof tooling

`key-cli prove` and `key-cli script` can neither run JML `\by` scripts nor save
proofs. `driver/Drv.java` loads a contract, runs a KeY proof script (`.kps`)
through the KeY API and saves the result with `ProofSaver`.

`tree/` holds the scripts used for the `Tree` contracts (`pi*`, `binarySearchInvariantLemma`,
`treeSearchInvariantLemma`, `build`). The `*.sh` wrappers hard-code scratch
paths and need adapting. Scripts for `build` and `treeSearchInvariantLemma*`
are incomplete: those proofs are still open.

After saving a proof, rewrite its `\javaSource` line to the path relative to the
proof file (e.g. `"../../java"`), then check it with `key-cli replay`.
