import Papers.RegularityTowerHeight.GridRatio

/- v2 (2.3). The normalization uses the actual mass in the other coordinate. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Real
variable {a A B s t x y : ℝ} {i j : ℤ}

theorem axis_bound (ha : 0 < a) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : dyad a i * s ≤ A) (hB : dyad a j * t ≤ B)
    (hx : 0 ≤ x) (hx' : x ≤ min (dyad a i) (dyad a j)) (hy : y^2 ≤ s*t) :
    x * y ≤ fade i j ^ 2 * (√A * √B) := by
  have hp := dyad_pos ha i
  have hq := dyad_pos ha j
  have h₁ := (mul_nonneg hp.le hs).trans hA
  have h₂ := (mul_nonneg hq.le ht).trans hB
  have h₃ := (pow_le_pow_left₀ hx hx' 2).trans (fade_pair ha i j)
  have h₄ := mul_le_mul h₃ hy (sq_nonneg _) (by positivity)
  have h₅ := mul_le_mul hA hB (by positivity) h₁
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt h₁,sq_sqrt h₂,← pow_mul,show 2*2 = (4:ℕ) by rfl]
  linarith only [h₄,mul_le_mul_of_nonneg_left h₅ (show 0 ≤ fade i j^4 by positivity)]

theorem min_geometric {z x y t : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : z ≤ x^2*t) (h₂ : z ≤ y^2*t) : z ≤ x*y*t := by
  rcases le_total x y with h|h
  · exact h₁.trans (mul_le_mul_of_nonneg_right (by rw [sq];gcongr) ht)
  exact h₂.trans (mul_le_mul_of_nonneg_right (by rw [sq];gcongr) ht)
end V2

#print axioms V2.axis_bound
#print axioms V2.min_geometric
end
end RegularityTowerHeight
