import Papers.RegularityTowerHeight.Shores

/- §78. Account for all ordered cross pairs with both choices of budget,
allowing unequal numbers of blocks and a remainder on either shore. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace Shores
variable {n : ℕ} (G : Fin n → Fin n → Bool) (p : Params)
  (P Q : Finpartition (univ : Finset (Fin n)))

theorem mass_card_comparison (hp : P.IsEquipartition) (hq : Q.IsEquipartition)
    (hl : 0 < P.parts.card) (hr : 0 < Q.parts.card) :
    ((failures G p P Q).card : ℝ) / (P.parts.card * (Q.parts.card : ℝ)) / 4 ≤
      ∑ z ∈ failures G p P Q, mass z.1 * mass z.2 ∧
    ∑ z ∈ failures G p P Q, mass z.1 * mass z.2 ≤
      4 * ((failures G p P Q).card : ℝ) / (P.parts.card * (Q.parts.card : ℝ)) := by
  have hl' : 0 < (P.parts.card : ℝ) := by exact_mod_cast hl
  have hr' : 0 < (Q.parts.card : ℝ) := by exact_mod_cast hr
  let S := failures G p P Q
  have parts (z) (hz : z ∈ S) : z.1 ∈ P.parts ∧ z.2 ∈ Q.parts :=
    mem_product.mp (mem_filter.mp hz).1
  constructor
  · calc
      _ = ∑ _z ∈ S, (1 / (2 * (P.parts.card : ℝ))) * (1 / (2 * (Q.parts.card : ℝ))) := by
        rw [sum_const,nsmul_eq_mul]
        unfold S
        ring
      _ ≤ _ := sum_le_sum fun z hz => mul_le_mul
        (mass_bounds P hp hl (parts z hz).1).1 (mass_bounds Q hq hr (parts z hz).2).1
        (by positivity) (mass_nonneg _)
  · calc
      _ ≤ ∑ _z ∈ S, (2 / (P.parts.card : ℝ)) * (2 / (Q.parts.card : ℝ)) :=
        sum_le_sum fun z hz => mul_le_mul (mass_bounds P hp hl (parts z hz).1).2
          (mass_bounds Q hq hr (parts z hz).2).2 (mass_nonneg _) (by positivity)
      _ = _ := by rw [sum_const,nsmul_eq_mul];unfold S;ring

theorem weighted_of_count (hp : P.IsEquipartition) (hq : Q.IsEquipartition)
    (hl : 0 < P.parts.card) (hr : 0 < Q.parts.card) (h : countOK G p P Q) :
    ∑ z ∈ failures G p P Q, mass z.1 * mass z.2 ≤ 4 * p.b := by
  have hl' : 0 < (P.parts.card : ℝ) := by exact_mod_cast hl
  have hr' : 0 < (Q.parts.card : ℝ) := by exact_mod_cast hr
  refine (mass_card_comparison G p P Q hp hq hl hr).2.trans ?_
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

theorem count_of_weighted (hp : P.IsEquipartition) (hq : Q.IsEquipartition)
    (hl : 0 < P.parts.card) (hr : 0 < Q.parts.card) (h : massOK G p P Q) :
    ((failures G p P Q).card : ℝ) ≤ 4 * p.b * P.parts.card * Q.parts.card := by
  have hl' : 0 < (P.parts.card : ℝ) := by exact_mod_cast hl
  have hr' : 0 < (Q.parts.card : ℝ) := by exact_mod_cast hr
  have hk := (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mp
    ((mass_card_comparison G p P Q hp hq hl hr).1.trans h)
  exact ((div_le_iff₀ (by positivity)).mp hk).trans_eq (by ring)

end Shores

#print axioms Shores.mass_card_comparison
#print axioms Shores.weighted_of_count
#print axioms Shores.count_of_weighted
end
end RegularityTowerHeight
