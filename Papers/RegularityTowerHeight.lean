import Papers.RegularityTowerHeight.IndependentV2
import Papers.RegularityTowerHeight.GeneralUpper
import Papers.RegularityTowerHeight.UndoAuxiliary
import Papers.RegularityTowerHeight.CutSum
import Papers.RegularityTowerHeight.FixedPowers

/-!
Optimal Tower Heights for Regularity Partitions, 2026-12-17, v2.
Lean certificate for the common and independent partition theorems.
See the repository README for the correspondence and proof variants.
-/

namespace RegularityTowerHeight

#check V2.theorem_1_1
#check V2.candidate_v2
#check V2.theorem_1_2
#check V2.finite_optimal_v2
#check V2.weighted_optimal_v2
#check V2.diagonal_v2
#check V2.diagonal_weighted_v2
#check V2.same_matrix_v2
#check V2.fixed_powers
#check V2.Measured.common_weighted
#check V2.Measured.independent_atomless
#check V2.Measured.undo_both
#check V2.Measured.undo_common

#print axioms V2.theorem_1_1
#print axioms V2.candidate_v2
#print axioms V2.theorem_1_2
#print axioms V2.finite_optimal_v2
#print axioms V2.weighted_optimal_v2
#print axioms V2.diagonal_v2
#print axioms V2.diagonal_weighted_v2
#print axioms V2.same_matrix_v2
#print axioms V2.fixed_powers
#print axioms V2.Measured.common_weighted
#print axioms V2.Measured.independent_atomless
#print axioms V2.Measured.undo_both
#print axioms V2.Measured.undo_common
#print axioms V2.Measured.one_sided
#print axioms V2.Measured.cut_iff
#print axioms V2.Measured.reverse
#print axioms V2.signed_gram
#print axioms V2.mixture
#print axioms V2.hidden_levels
#print axioms V2.common_upper
#print axioms V2.ordinary_tables
#print axioms V2.reset_tables
#print axioms V2.Region.detection
#print axioms V2.reset_step
#print axioms V2.error_increment
#print axioms V2.ordinary_square
#print axioms V2.Layout.forces
#print axioms V2.common_counterexample
#print axioms V2.independent_obstruction
#print axioms V2.rounding
#print axioms V2.common_failure
#print axioms V2.ten_failure

end RegularityTowerHeight
