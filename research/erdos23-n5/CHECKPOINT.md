# Erdős 23 on 25 vertices — Lean checkpoint

The exact upstream theorem remains open in this workspace. The proof files compile against formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The site returned `reported_solved_elsewhere` for the requested assignment. No lease or submission was created.

## Checked parts of Ferudun’s proof

[Erdos23Finite.lean](Erdos23Finite.lean) defines the minimum ordered monochromatic edge count. It proves that blowing up every vertex into an independent set of size r multiplies the minimum by r², including empty graphs and r = 0. It proves the rooted-cut inequality and the nonnegativity of a finite rank-one moment with independent extensions. The code also constructs the bipartite spanning subgraph from a coloring.

The final theorem `from_paper_estimates` concludes the exact upstream statement from two explicit mathematical hypotheses. They are the sufficiently-large Balogh–Clemen–Lidický estimate in the two density tails and the numerical middle-band estimate on 25 vertices. The Lean proof transfers the former by blow-up and rounds the latter using the exact rational error in the arXiv ancillary file. On 25 vertices the middle band consists of graphs with 78 through 99 edges. Both hypotheses still require proofs. [Ferudun, Sections 2–5](https://arxiv.org/html/2606.28041v1) · [Balogh–Clemen–Lidický, Theorem 1.2](https://arxiv.org/html/2103.14179)

## Coefficient checks for the middle band

[RootCoefficientAudit.lean](RootCoefficientAudit.lean) contains independent finite checks. I also replayed both examples against the author’s coefficient-producing code at revision `c888ed4a2fabfc84b561ce0276807ff6afb82c4d`.

1. The seven-root code uses one labeled representative per isomorphism type and divides its exact-label match count by the total number of ordered injections. On the nine-vertex state containing a single edge, the empty root type contributes 5/12. A specified single-edge labeling contributes 1/36. All other representatives contribute zero. The sum is 4/9. The paper’s partition identity needs total mass 1. For this example the single-edge term needs the multiplicity 21. Lean checks the count for every possible choice of representative edge. [Type selection](https://github.com/AlperTheKing/ErdosProblems/blob/c888ed4a2fabfc84b561ce0276807ff6afb82c4d/bridge/flagsdp/run_k7b.py) · [Exact-label matching](https://github.com/AlperTheKing/ErdosProblems/blob/c888ed4a2fabfc84b561ce0276807ff6afb82c4d/bridge/flagsdp/deficit_tensor.cpp) · [Normalization](https://github.com/AlperTheKing/ErdosProblems/blob/c888ed4a2fabfc84b561ce0276807ff6afb82c4d/bridge/flagsdp/cpp_precompute.py)
2. On a three-vertex path plus seven isolated vertices, removing either edge’s endpoints leaves eight isolated roots. The eight-root code breaks the canonical-label tie by input order. Use the legal profile rule “adjacent to canonical anchor zero.” Labeling the path 0–1–2 produces zero monochromatic ordered edges. Reversing all labels gives four. The producer’s decomposition routine reproduces both counts. Averaging over the eight possible first anchors gives 28/8 under both labelings. A coefficient used for an unlabeled state needs an invariance argument, an invariant rule, or an average over the tied labels. [Decomposition code](https://github.com/AlperTheKing/ErdosProblems/blob/c888ed4a2fabfc84b561ce0276807ff6afb82c4d/bridge/flagsdp/precompute_u8_decomp.py) · [Canonical labeling](https://github.com/AlperTheKing/ErdosProblems/blob/c888ed4a2fabfc84b561ce0276807ff6afb82c4d/bridge/flagsdp/compute_U8.py)

These tests concern intermediate coefficient conventions. The effect on the final weighted certificate is undetermined. To resume this route, recover the actual Boolean rules with nonzero multipliers, apply the label multiplicities in the seven-root rows and symmetrize the eight-root rows, then recompute the residuals over all states. For the 25-vertex case a normalized error strictly below 2/625 suffices by parity of the ordered cost. The arXiv ancillary package omits the full row cache. The saved verifier verdict alone cannot discharge this obligation.

## Replay

Set `audit_dir` to the absolute path of this directory. From the root of the formal-conjectures checkout at the revision above, run

```sh
lake build 'FormalConjectures.ErdosProblems.«23»' || exit 1
for src in "$audit_dir"/*.lean; do
  lake env lean "$src" || exit 1
done
```

## Final replay and additional checked results

- [C5HomCut.lean](C5HomCut.lean) proves the full deletion conclusion for every graph admitting a homomorphism to the five-cycle. Its general theorem allows up to 5n vertices and n² deletions.
- [RootNormalization.lean](RootNormalization.lean) proves the corrected root partition with orbit multiplicities, for independent tuple sampling and for sampling distinct vertices. It also proves relabeling invariance after symmetrization.
- [FiniteRootCut.lean](FiniteRootCut.lean) proves the exact score identity for a finite alternative using k roots and two distinct additional vertices. Numerical six- and seven-vertex relaxations did not yield a certificate for the 99-edge case. Their floating-point solver output is exploratory.
- [McKayCatalogue.lean](McKayCatalogue.lean) encodes the six graph6 records, their edge counts, twenty explicit edge-disjoint five-cycles per record, and optimal bipartitions. Exhaustiveness of McKay’s enumeration is still external. [Original archive](https://users.cecs.anu.edu.au/~bdm/data/minbip.tar)
- [BCLNotes.md](BCLNotes.md) records the search for a usable coefficient certificate for the density tails. For the Ferudun route, a corrected weighted bound below 52/625 on the ordered cost density would suffice for 25 vertices. The earlier coefficient checks leave open whether that bound holds for the corrected combination.

## Corrected row reconstruction

[Exact replay and search checkpoint](certificate/README.md) records the follow-up test. Both corrected collections pass on the saved primal vector. An exact three-state obstruction shows why these two collections and edge density alone cannot certify the universal bound. The original indexed row pool was unavailable, and the fresh search did not obtain a complete replacement certificate.
