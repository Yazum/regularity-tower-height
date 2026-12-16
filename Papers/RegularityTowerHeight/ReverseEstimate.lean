import Papers.RegularityTowerHeight.RowProjection

/- v2 (2.1). Use both signs to bound the L¹ norm and then the squared L² norm. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] [DecidableEq X]
    {P Q R : Cells X} {W : X × X → ℝ} {ξ : ℝ}

theorem reverse_estimate (h : clean P Q W ξ) (hb : Bounded W) :
    squareAvg (gap P Q W) ≤ volume (uniform (X × X)) (fun z => |gap P Q W z|) ∧
    volume (uniform (X × X)) (fun z => |gap P Q W z|) ≤ 2*ξ := by
  constructor
  · refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (uniform_nonneg z)
    have hg := gap_bound (P := P) (Q := Q) hb z
    rw [← sq,← sq_abs,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) hg
  have h₁ := box_pair h (fun x => 0 ≤ x) 1 (by norm_num)
  have h₂ := box_pair h (fun x => x < 0) (-1) (by norm_num)
  rw [two_mul]
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
  unfold pair dot volume
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : 0 ≤ gap P Q W z
  · simp [hz,not_lt_of_ge hz,abs_of_nonneg hz]
  simp [hz,lt_of_not_ge hz,abs_of_neg (lt_of_not_ge hz)]

theorem reverse_energy (h : clean P Q W ξ) (hb : Bounded W) :
    index (blocks P (points X)) W - index (blocks P Q) W ≤ 2*ξ :=
  (index_diff ((Finer.refl P).blocks (points_finer Q)) W).ge.trans
    ((reverse_estimate h hb).1.trans (reverse_estimate h hb).2)

theorem refine_one [Nonempty X] (P Q : Cells X) (hb : Bounded W) (hξ : 0 < ξ) :
    ∃ R, Finer R Q ∧ R.parts.card ≤ Q.parts.card * 2^(P.parts.card*⌊1/ξ^2⌋₊) ∧
      clean P R W ξ ∧ squareAvg (gap P R W) ≤ 2*ξ := by
  obtain ⟨R,hr,hs,hc⟩ := one_sided (W := W)
    (fun z => (abs_of_nonneg (hb z).1).trans_le (hb z).2) hξ P Q
  exact ⟨R,hr,hs,hc,(reverse_estimate hc hb).1.trans (reverse_estimate hc hb).2⟩
end V2

#print axioms V2.reverse_estimate
#print axioms V2.reverse_energy
#print axioms V2.refine_one
end
end RegularityTowerHeight
