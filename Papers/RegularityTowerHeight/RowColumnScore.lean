import Papers.RegularityTowerHeight.MeasureReverse

/- v2 §2.2. The column test cancels for the second term. Only the row threshold enters its price. -/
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

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem col_score (p : Params) (hu : 0 < p.u) (hv : 0 < p.v)
    (hc : familyCut μ ν W P Q ξ) :
    p.ε/2 * (p.u*p.v) * colBad μ ν W p P Q ≤ ξ := by
  have claim (j : Fin n) (i : Fin m) : ∃ F : Probe (P.cell i) (Q.cell j),
      p.ε/2 * (p.u*p.v) * penalty μ ν (colFail μ ν W p) (P.cell i) (Q.cell j) ≤
        F.score μ ν W := by
    unfold penalty
    split
    · rename_i hf
      obtain ⟨S,hs,hS,T,ht,hT,ha,hb,hd⟩ := hf
      refine ⟨⟨S,T,hs,ht,hS,hT⟩,?_⟩
      rw [mul_assoc (p.ε/2),mul_mul_mul_comm p.u]
      exact mul_le_mul hd.le (mul_le_mul ha hb
        (mul_nonneg hv.le measureReal_nonneg) measureReal_nonneg)
        (mul_nonneg (mul_nonneg hu.le measureReal_nonneg) (mul_nonneg hv.le measureReal_nonneg))
        (abs_nonneg _)
    · refine ⟨⟨P.cell i,Q.cell j,Set.Subset.rfl,Set.Subset.rfl,P.measurable i,Q.measurable j⟩,?_⟩
      rw [mul_zero]
      exact mul_nonneg (abs_nonneg _) (Probe.area_pos _ _ _)
  choose F hf using claim
  unfold colBad
  rw [total_swap]
  unfold total
  simp_rw [mul_sum]
  exact (sum_le_sum fun j _ => sum_le_sum fun i _ => hf j i).trans (hc F)

theorem block_le (h : Kernel W) (A : Set X) (B : Set Y) :
    blockEnergy μ ν W A B ≤ columnEnergy μ ν W A B := by
  apply sub_nonneg.mp
  rw [(deviation_square μ ν A B h).1]
  apply integral_nonneg
  intro x
  dsimp only [quad,Pi.zero_apply]
  rw [← mul_div_assoc]
  exact div_nonneg (mul_self_nonneg _) measureReal_nonneg

theorem column_total (h : Kernel W) :
    total P Q (columnEnergy μ ν W) = ∑ j, columnEnergy μ ν W Set.univ (Q.cell j) := by
  rw [total_swap]
  exact sum_congr rfl fun j _ => P.split.integral (h.col_int μ ν (Q.cell j))

theorem row_score (p : Params) (h : Kernel W) (he : 0 < p.ε) :
    (p.ε/2)^2 * p.u * rowBad μ ν W p P Q ≤
      total P Q (columnEnergy μ ν W) - total P Q (blockEnergy μ ν W) := by
  rw [le_sub_iff_add_le,add_comm]
  unfold rowBad total
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  unfold penalty
  split
  · rename_i hf
    obtain ⟨S,hs,hS,ha,hd⟩ := hf
    let U := fun _ : Unit => S
    have ht := atom_split (P.measurable i) (U := U) (fun _ => hS)
    have hg := h.row_gain μ ν ht () hs (by positivity : 0 ≤ p.ε/2) hd.le
    refine le_trans ?_ ((hg.trans (sum_le_sum fun w _ => block_le μ ν h _ _)).trans_eq
      (ht.integral (h.col_int μ ν (Q.cell j))))
    apply add_le_add le_rfl
    rw [mul_assoc ((p.ε/2)^2)]
    rw [← mul_assoc p.u]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha measureReal_nonneg) (sq_nonneg _)
  · rw [mul_zero,add_zero]
    exact block_le μ ν h _ _
end Measured
end V2

#print axioms V2.Measured.col_score
#print axioms V2.Measured.block_le
#print axioms V2.Measured.column_total
#print axioms V2.Measured.row_score
end
end RegularityTowerHeight
