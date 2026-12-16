import Papers.RegularityTowerHeight.BothRound
import Papers.RegularityTowerHeight.SameMatrix
import Papers.RegularityTowerHeight.ClassicalV2

/- v2 Theorem 1.2, (1.1), and the same-matrix separation with the revised upper bounds. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Shores
universe i j

theorem finite_optimal_v2 : Optimal FiniteBound :=
  optimal_of_both Measured.finite_upper (fun _ hp _ hk => finite_lower hp hk)

theorem weighted_optimal_v2 : Optimal KernelBound.{i,j} :=
  optimal_of_both Measured.weighted_upper (fun _ hp _ hk => weighted_lower hp hk)

theorem theorem_1_2 : Independent.{i,j} := ⟨finite_optimal_v2,weighted_optimal_v2⟩

theorem diagonal_v2 : Diagonal FiniteBound :=
  diagonal_of Measured.finite_upper (fun _ hp _ hk => finite_lower hp hk)

theorem diagonal_weighted_v2 : Diagonal KernelBound.{i,j} :=
  diagonal_of Measured.weighted_upper (fun _ hp _ hk => weighted_lower hp hk)

theorem same_matrix_v2 : MatrixSeparation := separation_of Measured.finite_upper
end V2

#print axioms V2.finite_optimal_v2
#print axioms V2.weighted_optimal_v2
#print axioms V2.theorem_1_2
#print axioms V2.diagonal_v2
#print axioms V2.diagonal_weighted_v2
#print axioms V2.same_matrix_v2
end
end RegularityTowerHeight
