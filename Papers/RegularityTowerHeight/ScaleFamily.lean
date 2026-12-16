import Papers.RegularityTowerHeight.LeastScale

/- v2 §4. Scales indexed by position within the finite family. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
structure Scales (τ : ℝ) where
  pos : 0 < τ
  r : ℕ
  q : Fin r → ℝ
  first : ∃ j, q j = τ
  range : ∀ j, q j = τ ∨ charge * τ ≤ q j
  one : ∀ j, q j ≤ 1
  cover : ∀ x, charge*τ ≤ x → x ≤ 1 → ∃ j, q j ≤ x ∧ x < 2*q j ∧ charge * τ ≤ q j

variable {τ : ℝ} (D : Scales τ)
theorem Scales.count (D : Scales τ) : 0 < D.r := by
  obtain ⟨j,_⟩ := D.first
  exact Nat.zero_le j.val |>.trans_lt j.isLt

theorem Scales.lower (j) : τ ≤ D.q j := by
  rcases D.range j with h|h
  · exact h.ge
  unfold charge at h
  linarith [D.pos]

theorem Scales.positive (j) : 0 < D.q j := D.pos.trans_le (D.lower j)

theorem Scales.ne (j) (h : charge * τ ≤ D.q j) : D.q j ≠ τ := by
  unfold charge at h
  linarith [D.pos]
end V2

#print axioms V2.Scales.lower
#print axioms V2.Scales.ne
end
end RegularityTowerHeight
