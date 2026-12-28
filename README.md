# Counting overlapping families of distinct induced paths in distance-hereditary graphs

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology.

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Statement](CLAIM.txt) · [Proof entry](lean/Result.lean) · [Audit](lean/Audit.lean)

## What is counted

Paths are sets of vertices, including singletons. A family has no repetitions and no order. The output records its size, number of covered vertices, number covered exactly once, and the count. The paper gives the precise input promise, proof, prior results and two implementations of the recurrence.

The manuscript extends the counting question beyond the minimum cover and partition problems of Das and Santra, [arXiv:2612.04442v1](https://arxiv.org/abs/2612.04442v1). We do not claim priority for these minima or for the disjoint partition case. The joint problem is formulated here.

## Reproduce

In the directory containing this README, with Python 3.12 and the standard library, run

~~~sh
cd python
python3 -EsB pathcount.py < p3.json | cmp - p3.out
python3 -EsB first_check.py | cmp - first.v2.out
python3 -EsB verify.py | cmp - verify.out
cd ..
~~~

The input numbers vertices from zero. Each leaf is a vertex number. An internal record contains an operation name and two indices of earlier nodes, left then right. The last node is the root. In the example the four row sums are 1, 6, 15 and 20. The cell (2,3,2) has value 4.

For Lean 4.33.1 use the pinned Git dependencies in [lake-manifest.json](lean/lake-manifest.json). From a clean checkout with the matching Lean binaries on PATH, a prebuilt packages directory and a fresh output path:

~~~sh
(cd lean && sha256sum -c sources.sha256)
python3 -IB check.py /path/to/packages build-replay
~~~

To obtain the dependencies with Lake, run the following from the source root, then use lean/.lake/packages as the packages directory.

~~~sh
(cd lean && lake exe cache get)
~~~

The checker verifies dependency revisions and tracked files, compiles every local module from source, replays each with leanchecker, checks transitive axiom reports and rejects a changed singleton statistic. The output directory must not exist. The negative test intentionally returns a nonzero Lean status, checked by the driver. The checker requires no additional Python packages.

## Verification scope

The primary declaration is `Path103.original : Path103.Original`. [Result](lean/Result.lean) states the contract. [Algorithm](lean/Algorithm.lean) implements the full six-state grid. It is intentionally conservative and very expensive even for small graphs. Use the sparse Python program for experiments.

* [Graph](lean/Graph.lean) defines a path by an existential order with adjacency exactly between consecutive positions. [Expression](lean/Expression.lean) and [Cut](lean/Cut.lean) specify the input. Pairwise disjointness at internal nodes and exhaustion at the root yield the leaf bijection. There is no assumption that a recognizer returns the right answer.
* [Transition](lean/Transition.lean) and [Arms](lean/Arms.lean) identify the six states. [Relabel](lean/Relabel.lean) transports both statistics to the actual vertex labels. [Formula](lean/Formula.lean), [Orbit](lean/Orbit.lean) and [CycleEval](lean/CycleEval.lean) connect signed cancellation and the two-row derangement recurrence to the exact quotient.
* [TableVertices](lean/TableVertices.lean) counts fibres of fixed words. [TableGrid](lean/TableGrid.lean) and [TableCache](lean/TableCache.lean) replace the semantic word enumeration by finite arrays of counts, direct projections and a cache at each node. [Algorithm](lean/Algorithm.lean) proves membership equivalence for all indices and values.
* [TableArithmetic](lean/TableArithmetic.lean), [TableCost](lean/TableCost.lean), [TableWork](lean/TableWork.lean), [Work](lean/Work.lean), [OuterBudget](lean/OuterBudget.lean) and [Uniform](lean/Uniform.lean) bound intermediate values, grid visits, row scans, outer arithmetic, and their sum. [OuterEncoding](lean/OuterEncoding.lean) handles fixed-width binary output. The closed polynomial is independent of the expression and graph.
* The cost theorem uses the explicit arithmetic and finite-loop charges described in Section 5. The justification of their implementation by elementary bit operations is mathematical. It does not verify a compiler, a processor, Python, or the sharper five-live-state exponent. The two implementations are compared by the proof of the recurrence and finite tests. No external numerical certificate enters the proof.

## Attribution and licensing

Bowen Zuo provided the ideas, decisions and methods. AI assisted with code writing and related tasks. Xiaojuan Luo supervised the research direction. See [NOTICE](NOTICE) for the scope of the [software licence](LICENSE). The paper is separately copyrighted.
