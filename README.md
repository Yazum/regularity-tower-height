# Optimal tower heights for Szemerédi’s regularity lemma

Lean 4 formalization of the paper by **Ruonan Li and Chuandong Xu**
(17 December 2026). This repository contains the proofs and build
configuration, not the manuscript.

The paper shows that requiring the same partition on both axes of an
adjacency matrix changes the optimal tower height. When all four parameters are
$\varepsilon$, the height is
$\Theta(\varepsilon^{-9/2}/\log(1/\varepsilon))$ for a common equitable
partition and $\Theta(\varepsilon^{-4})$ for independent row and column
partitions. The separation holds even for the same symmetric adjacency matrix.

## Reproducing the checks

Install [Elan](https://github.com/leanprover/elan) and Git, then run:

```sh
git clone https://github.com/Yazum/regularity-tower-height.git
cd regularity-tower-height
lake exe cache get
lake build
lake env lean Papers/RegularityTowerHeight.lean
```

`lake exe cache get` retrieves Mathlib's build cache. The toolchain and
manifest pin Lean 4.30.0 and Mathlib v4.30.0. The last command prints
the types of 13 declarations and reports the axiom dependencies of 32.
The only axioms used by these proofs are `propext`, `Classical.choice`
and `Quot.sound`. Neither main theorem assumes any unproved mathematical
result.

To use the proofs, import [the entry module](Papers/RegularityTowerHeight.lean):

```lean
import Papers.RegularityTowerHeight

#check RegularityTowerHeight.V2.theorem_1_1
#check RegularityTowerHeight.V2.theorem_1_2
#check RegularityTowerHeight.V2.same_matrix_v2
```

## Correspondence with the paper

All names in the table are relative to `RegularityTowerHeight.V2`.
The namespace `V2` and the working title *Optimal Tower Heights for
Regularity Partitions* in the source files refer to the same manuscript.
The [original verification tag](https://github.com/Yazum/regularity-tower-height/tree/manuscript-v2-lean-v1)
identifies the same Lean sources, not a preprint version number.

| Manuscript | Declarations | Source |
| --- | --- | --- |
| Theorem 1.1: common equitable partitions, ordered pairs of distinct classes | `theorem_1_1`, `candidate_v2` | [ClassicalV2](Papers/RegularityTowerHeight/ClassicalV2.lean) |
| Theorem 1.2: independent partitions, including the finite and weighted kernel formulations | `theorem_1_2`, `finite_optimal_v2`, `weighted_optimal_v2` | [IndependentV2](Papers/RegularityTowerHeight/IndependentV2.lean) |
| Equation (1.1) and the separation for the same adjacency matrix | `diagonal_v2`, `diagonal_weighted_v2`, `same_matrix_v2` | [IndependentV2](Papers/RegularityTowerHeight/IndependentV2.lean) |
| Four fixed positive powers of a common parameter | `fixed_powers` | [FixedPowers](Papers/RegularityTowerHeight/FixedPowers.lean) |
| Measurable upper bounds and removal of auxiliary coordinates | `Measured.common_weighted`, `Measured.independent_atomless`, `Measured.undo_common`, `Measured.undo_both` | [GeneralUpper](Papers/RegularityTowerHeight/GeneralUpper.lean), [UndoAuxiliary](Papers/RegularityTowerHeight/UndoAuxiliary.lean) |

In Theorem 1.2 the finite partitions have the same number of classes
on both sides, and all cross pairs count. The four-parameter bound is
$\Theta(1/(b\varepsilon^2\max\{u,v\}))$ for relative test sizes $u,v$,
density tolerance $\varepsilon$ and exceptional proportion $b$.
Writing $\rho$ and $\lambda$ for the minimum and maximum of these four
parameters, the estimate holds as they tend to zero with
$\lambda\log^2(1/\rho)\to 0$. The weighted formulation allows auxiliary
coordinates and fractional tests.

## Proof guide

- **Section 2.** `Measured.one_sided` and `Measured.reverse` give the two
  refinement steps. For the common partition, see `signed_gram`,
  `mixture`, `hidden_levels` and `common_upper`.
- **Section 3.** `ordinary_tables` and `reset_tables` fix the tables before
  the partition is chosen. See `Region.detection`, `reset_step` and
  `independent_obstruction` for the lower bound.
- **Section 4.** `ordinary_square`, `error_increment` and `Layout.forces`
  control the accumulation of losses for a common partition.
- **Section 5.** See `rounding`, `common_failure` and `ten_failure` for the
  passage to finite graphs. The lower bounds only require arbitrarily
  large orders divisible by a suitable common denominator.

The formal proofs follow the simplified arguments but are not a
line-by-line transcription. For general symmetric kernels the proof
first approximates by finite tables with equal cell masses. It uses
increments of the running maximum for the maximal inequality and a
doubly stochastic completion followed by Birkhoff's theorem for the
two-copy argument. Sampled words are trimmed to the prescribed weight;
fractional tests are reduced to endpoints by linearity.

## AI use

ChatGPT 6.3 Astra developed the constructions and proofs, including the
simplifications in this version. AI also checked the mathematical arguments
and prepared the draft and the Lean formalization.

## License

The original Lean code in this repository is licensed under the
[Apache License, Version 2.0](LICENSE). This license does not cover the
paper. Lean, Mathlib and other dependencies retain their own licenses.
