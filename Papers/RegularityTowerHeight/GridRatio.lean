import Papers.RegularityTowerHeight.SignedGrid

/- v2 (2.3). Ratio estimate for either coordinate of the normalized tensor. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {a : ℝ} {i j : ℤ}

theorem fade_symm (i j : ℤ) : fade i j = fade j i := by
  unfold fade
  rw [show (i-j).natAbs = (j-i).natAbs by omega]

theorem fade_fourth (ha : 0 < a) (h : i ≤ j) : dyad a i ≤ fade i j ^ 4 * dyad a j := by
  let k := (i-j).natAbs
  have he : j = i + (k : ℤ) := by unfold k;omega
  have ht : dyad a j = dyad a i * (2:ℝ)^k := by
    unfold dyad
    conv_lhs => rw [he,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]
    ring
  rw [ht]
  have hm : 1 ≤ ((7/8:ℝ)^4 * 2)^k := one_le_pow₀ (by norm_num)
  rw [mul_pow,← pow_mul,mul_comm 4 k,pow_mul] at hm
  exact (le_mul_of_one_le_left (dyad_pos ha i).le hm).trans_eq (by unfold fade k;ring)

theorem fade_pair (ha : 0 < a) (i j : ℤ) :
    min (dyad a i) (dyad a j) ^ 2 ≤ fade i j ^ 4 * (dyad a i * dyad a j) := by
  have hs (l k : ℤ) (h : l ≤ k) :
      min (dyad a l) (dyad a k) ^ 2 ≤ fade l k ^ 4 * (dyad a l * dyad a k) := by
    refine (pow_le_pow_left₀ (le_min (dyad_pos ha l).le (dyad_pos ha k).le)
      (min_le_left _ _) 2).trans ?_
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (fade_fourth ha h) (dyad_pos ha l).le).trans_eq (by ring)
  rcases le_total i j with h|h
  · exact hs i j h
  rw [min_comm,fade_symm,mul_comm (dyad a i)]
  exact hs j i h
end V2

#print axioms V2.fade_fourth
#print axioms V2.fade_pair
end
end RegularityTowerHeight
