import Papers.RegularityTowerHeight.MeasureSquare
import Papers.RegularityTowerHeight.MeasureImprove

/- v2 Lemma 2.1. Reverse inequality on arbitrary probability spaces, stated in the opposite orientation. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m n : ℕ} (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : X × Y → ℝ} (P : Partition X m) (Q : Partition Y n) {ξ : ℝ}

theorem reverse (h : Kernel W) (hc : familyCut ν μ (fun z => W z.swap) Q P ξ) :
    total P Q (columnEnergy μ ν W) - total P Q (blockEnergy μ ν W) ≤
      total P Q (lOne μ ν W) ∧ total P Q (lOne μ ν W) ≤ 2*ξ := by
  constructor
  · unfold total
    simp only [← sum_sub_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      (deviation_square μ ν _ _ h).2
  choose S hs hm ht using fun i j => signed_part μ ν (P.cell i) (Q.cell j) h (P.measurable i)
  let F := fun i j => (⟨Q.cell j,S i j,Set.Subset.rfl,hs i j,Q.measurable j,hm i j⟩ :
    Probe (Q.cell j) (P.cell i))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc F) (by norm_num : (0:ℝ) ≤ 2))
  simp only [total,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [show (F i j).score ν μ (fun z => W z.swap) = _ from
    probe_deviation μ ν (P.cell i) (Q.cell j) h (S i j) (hs i j) (hm i j) (Q.measurable j)]
  exact ht i j
end Measured
end V2

#print axioms V2.Measured.reverse
end
end RegularityTowerHeight
