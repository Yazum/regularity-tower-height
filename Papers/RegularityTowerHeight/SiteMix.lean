import Papers.RegularityTowerHeight.FiniteEvents
import Papers.RegularityTowerHeight.CutTests

/- §3.4. A cut estimate controls all choices of the uncovered fraction after partitioning. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {s : ℕ} {α ξ : ℝ}

/-- The orientation has already been chosen when a site table is read. -/
structure SiteBound (U : Fin s → Fin s → Prop) (α ξ : ℝ) : Prop where
  rect : ∀ A B : Finset (Fin s),
    |∑ i ∈ A, ∑ j ∈ B, (flag (U i j) - α)| ≤ ξ * (s:ℝ)^2
  row : ∀ i, |(∑ j, flag (U i j)) - α*s| ≤ ξ*s

variable {U : Fin s → Fin s → Prop}

theorem SiteBound.test (h : SiteBound U α ξ) (A : Finset (Fin s)) (f : Fin s → ℝ)
    (hf : Bounded f) :
    (∑ i ∈ A, ∑ j, flag (U i j)*f j) ≤ (A.card:ℝ)*(α*∑ j, f j) + ξ*(s:ℝ)^2 := by
  obtain ⟨B,_,ht⟩ := extremize univ f (fun j => ∑ i ∈ A, (flag (U i j) - α))
    (fun j _ => hf j)
  have hc := (abs_le.mp (h.rect A B)).2
  rw [sum_comm] at hc
  have hg := ht.trans hc
  simp_rw [mul_sum] at hg
  rw [sum_comm] at hg
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul] at hg
  simp_rw [mul_comm (f _) (flag _)] at hg
  linarith only [hg]

theorem SiteBound.bad_fraction (h : SiteBound U α ξ) (hα : 0 < α)
    (hξ : 100000000*ξ ≤ α) (f : Fin s → ℝ) (hf : Bounded f)
    (ht : (∑ j, f j) ≤ (s:ℝ)/1000) (A : Finset (Fin s))
    (ha : ∀ i ∈ A, α*s/100 ≤ ∑ j, flag (U i j)*f j) :
    100000*(A.card:ℝ) ≤ s := by
  have hl := (sum_le_sum ha).trans (h.test A f hf)
  rw [sum_const,nsmul_eq_mul] at hl
  by_cases hs : s = 0
  · subst s
    have hA := A.card_le_univ
    simp at hA
    simp [hA]
  have hn : 0 < (s:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hα.le)
    (Nat.cast_nonneg (α := ℝ) A.card)
  have hv := mul_le_mul_of_nonneg_right hξ (sq_nonneg (s:ℝ))
  apply le_of_mul_le_mul_left _ (mul_pos hα hn)
  linarith only [hl,hu,hv,mul_nonneg hα.le (sq_nonneg (s:ℝ))]

#print axioms SiteBound.test
#print axioms SiteBound.bad_fraction
end
end RegularityTowerHeight
