# Making-Every-Graph-Clustered
Making Every Graph Clustered


Making Every Graph Clustered
Ao Fan, Liying Kang, and Yongchun Lu

This repository contains the paper Making Every Graph Clustered and its Lean 4 formalization.
Paper and formalization
- [Paper (PDF)](MakingEveryGraphClustered.pdf)
- [Lean 4 source code](MakingEveryGraphClustered/)
- [Manuscript source](MakingEveryGraphClustered/paper/manuscript.tex)
- [Correspondence between the paper and Lean declarations](MakingEveryGraphClustered/COVERAGE.md)
- [Verification record](MakingEveryGraphClustered/VERIFICATION.txt)
Main results
For an $n$-vertex graph $G$, let $\tau(G)$ be its cluster editing distance and let $P(G)$ be the number of induced copies of the three-vertex path.
- Theorem 1.1. Every graph satisfies $\tau(G)^2\le nP(G)$. Equality holds if and only if $G$ is a cluster graph. The constant $1$ is best possible.
- Theorem 1.2. A deterministic algorithm finds a vertex partition of cost at most $\sqrt{nP(G)}$ in $O(n^5)$ time in the adjacency-matrix operation-count model.
- Theorem 1.3. If $\tau(G_n)/n^2\to\delta>0$, then asymptotic equality holds if and only if $\delta=1/(4k)$ for some positive integer $k$ and the graph sequence has property $\mathcal Q_k$.
The main Lean declarations are:
Paper result	Lean declaration	Source
Theorem 1.1	ClusterAnalysis.finite_inequality, ClusterAnalysis.best_real_constant	[FiniteTheorems.lean](MakingEveryGraphClustered/ClusterAnalysis/FiniteTheorems.lean)
Theorem 1.2	ClusterAnalysis.deterministic_algorithm	[FiniteTheorems.lean](MakingEveryGraphClustered/ClusterAnalysis/FiniteTheorems.lean)
Theorem 1.3	ClusterAnalysis.finite_structure_iff	[Main.lean](MakingEveryGraphClustered/ClusterAnalysis/Main.lean)


See the [coverage table](MakingEveryGraphClustered/COVERAGE.md) for all 16 numbered theorems, lemmas, and propositions. Problem 5.1 remains open, as in the manuscript.
Requirements
- Git
- Lean 4, installed through elan (see the official installation guide)
- Python 3 (for the verification script)
- Internet access for the initial dependency download and sufficient disk space for the dependencies and compiled files
The project pins Lean v4.32.0 in lean-toolchain. The graphon library and its dependencies, including mathlib, are pinned in lakefile.toml and lake-manifest.json. Use these versions for reproducibility. Do not update the dependency manifest before verification.
How to verify the proofs
Download or clone this repository. Open a terminal in the repository root and enter the Lean project directory:
cd MakingEveryGraphClustered
To download the available mathlib build cache (optional), run:
lake exe cache get
Then build all project proof modules, audit their transitive axioms, and run the algorithm examples:
python3 verify.py
For Windows, if Python is installed through the Python launcher, use py -3 verify.py instead. To additionally replay every compiled project module in the Lean kernel, run:
python3 verify.py --kernel-replay
On Windows, the corresponding command is:
py -3 verify.py --kernel-replay
The build, axiom audit, and examples can also be run separately without Python:
lake build
lake env lean Audit.lean
lake env lean --run Example.lean
The initial build needs to fetch and prepare the pinned dependencies. If the optional cache is unavailable, the build may need to compile dependencies from source. For interactive inspection, open the MakingEveryGraphClustered project directory (the directory containing lakefile.toml) in VS Code with the official Lean 4 extension installed.
Verification record
The [archived verification record](MakingEveryGraphClustered/VERIFICATION.txt) dated 4 December 2026 reports the following results for the released Lean source on Linux:
- All 115 project modules are reachable from the audit and were built successfully.
- All 2,742 project declarations were audited for transitive axiom dependencies.
- The only transitive axioms reported are propext, Classical.choice, and Quot.sound.
- No sorry, admit, or custom axioms were found in the project library sources.
- The Lean kernel replay of all 115 project modules completed successfully.
The results may be reproduced by running the commands above. The original source checksums are listed in SHA256SUMS.

The formalization uses mathlib and the pinned graphon library, including the latter's formalized graphon compactness theorem and counting lemma.
