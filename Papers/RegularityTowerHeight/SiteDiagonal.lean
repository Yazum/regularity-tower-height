import Papers.RegularityTowerHeight.RectSites

/- §3.4. Account for the omitted diagonal in symmetric site sampling. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {s : ℕ} {ξ α : ℝ} {D E : Cell s → ℝ}

theorem SiteBudget.diagonal (h : SiteBudget s ξ) : 1 ≤ ξ / 2 * s := by
  have hl : (ξ/8)^2 ≤ ξ / 2 := by nlinarith [h.low,h.high]
  linarith only [h.cut,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg s)]

theorem sum_diag (i : Fin s) (B : Finset (Fin s)) (ha : |α| ≤ 1) :
    |∑ j ∈ B, (if i = j then α else 0)| ≤ 1 := by
  by_cases h : i ∈ B <;> simp [h,ha]

theorem SiteErrors.join (h : SiteBudget s ξ) (hd : SiteErrors D ξ) (he : SiteErrors E ξ)
    (ha : |α| ≤ 1) {U : Fin s → Fin s → Prop}
    (hu : ∀ i j, flag (U i j) - α = D (i,j) + E (i,j) - if i = j then α else 0) :
    SiteBound U α ξ := by
  constructor
  · intro A B
    have hl : |∑ i ∈ A, ∑ j ∈ B, (if i = j then α else 0)| ≤ (s:ℝ) :=
      (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => sum_diag i B ha)).trans (by
        simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_le]
        simpa using A.card_le_univ))
    simp_rw [hu,sum_sub_distrib,sum_add_distrib]
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (hd.cut A B),abs_le.mp (he.cut A B),abs_le.mp hl,
      mul_le_mul_of_nonneg_right h.diagonal (Nat.cast_nonneg s)]
  · intro i
    rw [show α*s = ∑ _ : Fin s, α by simp [mul_comm],← sum_sub_distrib]
    simp_rw [hu,sum_sub_distrib,sum_add_distrib]
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (hd.row i),abs_le.mp (he.row i),abs_le.mp (sum_diag i univ ha),
      h.diagonal]

#print axioms SiteBudget.diagonal
#print axioms SiteErrors.join
end
end RegularityTowerHeight
