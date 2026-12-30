# Counting overlapping families of distinct induced paths in distance-hereditary graphs

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology

The 44 original Lean modules are unchanged. This supplement includes 28 additional modules. For a labelled distance-hereditary graph on n vertices and a supplied legal binary decomposition, we count unordered families of k distinct nonempty induced paths for 0 ≤ k ≤ n. We classify them by union size u and the number s of vertices covered exactly once, including every cell with 0 ≤ s ≤ u ≤ n. Paths are identified by their vertex sets and may overlap. The table excludes larger families. The five-state construction drops a dead state. The six-state calculation keeps all 36 ordered child pairs in the factorial denominator. The operation bounds use the cost models defined in the development. They do not predict the running time or memory usage of a specific implementation.

The earlier manuscript is in paper/main.pdf at the repository root. Path103.Full.same_input in S/lean/Unified103.lean compares both computations for the same input. The five-state bound on padded visits counts loop iterations. S/reference.json identifies the separate revision by its file digests. For the five entry points see S/graph.json and S/tests/readCombined.txt. The 1,041 explicit declarations and their transitive axioms appear in S/explicit.tsv. The audit includes 45 generated partial helpers that Lean skips during kernel replay. Two modules contain an auxiliary theorem with the same generated name. The inventory retains both records.

## Reproducing the checks

Use Linux aarch64, Python 3.12, Bash, Git, GNU coreutils and Lean 4.33.1. Prepare the external packages at the nine Git revisions in S/lean/lake-manifest.json. Use nine separate clean checkouts under the package directory. Eight must have their compiled libraries in .lake/build/lib/lean. The ninth, Cli, must be present at the pinned revision as a source checkout, with no Cli/.lake/build/lib/lean directory, even an empty one. The runner checks that layout before it compiles the first module. Use a separate checkout for Cli if your usual workspace already has that directory. Supply the root of the Lean toolchain containing bin/lean. Choose a fresh output path outside the source and dependencies.

    bash S/run.sh /path/to/new-output /path/to/packages /path/to/toolchain

The runner checks the sources and toolchain, builds each of the 72 modules with an empty project object directory, runs leanchecker, checks six positive tests and verifies rejection of 13 false claims across six further tests. It then compares the constant inventory, types, transitive axioms and imported object digests with the reference build. A different toolchain or differently built dependencies can prevent a byte match. The external libraries are inputs and are not rebuilt by this command.

Bowen Zuo provided the ideas, decisions and methods. Xiaojuan Luo supervised the research direction. OpenAI Codex assisted with the proofs, Lean code, verification and documentation. The repository's Apache 2.0 licence covers the original software.
