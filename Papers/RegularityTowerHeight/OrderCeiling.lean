import Papers.RegularityTowerHeight.RoundClasses
import Papers.RegularityTowerHeight.RoundingCost

/- v2 §5.1. Bound the specific ceilings m,K and the finite cutoff in eleven more tower levels. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {h n m : ℕ} {δ ξ : ℝ}

theorem quota_ceiling (hδ : 0 < δ) (h1 : δ ≤ 1) (hh : 5 ≤ tower h)
    (ht : 1000 ≤ δ^3 * tower h) : quotaCount (tower h) δ ≤ tower (h+2) := by
  apply Nat.ceil_le.mpr
  rw [div_le_iff₀ hδ,mul_comm _ δ]
  have h3 := pow_le_pow_of_le_one hδ.le h1 (by decide : 1 ≤ 3)
  rw [pow_one] at h3
  have hb := (cube_budget hδ hh ht).trans
    (mul_le_mul_of_nonneg_right h3 (tower_top _).le)
  have hs : (5:ℝ) ≤ tower h := by exact_mod_cast hh
  nlinarith only [hb,hs]

theorem weak_ceiling (hξ : 0 < ξ) (hh : 5 ≤ tower h) (ht : ξ⁻¹ ≤ (tower h:ℝ)) :
    weakCount ξ ≤ tower (h+3) := by
  have ha := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/ξ^2)
  rw [one_div,← inv_pow] at ha
  have hb := pow_le_pow_left₀ (inv_pos.mpr hξ).le ht 2
  have h5 : (5:ℝ) ≤ tower h := by exact_mod_cast hh
  have hc : 2*(⌈1/ξ^2⌉₊+1) ≤ tower (h+2) := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    rw [one_div,← inv_pow]
    have hp : (tower h:ℝ)^2 ≤ (tower h:ℝ)^3 := by
      rw [pow_succ];exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
    have hq : 25 ≤ (tower h:ℝ)^2 := by nlinarith
    linarith only [ha,hb,hp,hq,tower_cube hh]
  unfold weakCount
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,tower]
  exact Nat.pow_le_pow_right (by decide) hc

theorem cut_ceiling (hδ : 0 < δ) (hh : 5 ≤ tower h)
    (ht : 1000 ≤ δ^3 * tower h) (hm : 0 < m) (hm' : m ≤ tower h) :
    weakCount (cutSize m δ) ≤ tower (h+5) := by
  have hb := hh.trans (tower_mono (Nat.le_add_right h 2))
  apply weak_ceiling (by unfold cutSize; positivity) hb
  rw [cutSize,inv_div,div_le_iff₀ (by positivity)]
  have ha := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_le.mpr hm') 2
  linarith only [ha,cube_budget hδ hh ht,sq_nonneg (m:ℝ)]

theorem order_ceiling (hδ : 0 < δ) (h1 : δ ≤ 1) (hh : 5 ≤ tower h)
    (ht : 1000 ≤ δ^3 * tower h) (hn : tower (h+11) ≤ n) :
    largeOrder (quotaCount (tower h) δ) n δ := by
  let m := quotaCount (tower h) δ
  have hb (j : ℕ) : 5 ≤ tower (h+j) := hh.trans (tower_mono (Nat.le_add_right _ _))
  have ht' (j : ℕ) : 1000 ≤ δ^3 * tower (h+j) :=
    ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (tower_mono (Nat.le_add_right h j))) (pow_nonneg hδ.le 3))
  have hm : 0 < m := Nat.ceil_pos.mpr (by have := tower_top h; positivity)
  have hm' : m ≤ tower (h+2) := quota_ceiling hδ h1 hh ht
  have hK : weakCount (cutSize m δ) ≤ tower (h+7) := cut_ceiling hδ (hb 2) (ht' 2) hm hm'
  have hK' : (weakCount (cutSize m δ):ℝ)+1 ≤ 2*(tower (h+9):ℝ) := by
    have ha := hK.trans (tower_mono (show h+7 ≤ h+9 by omega))
    exact_mod_cast (show weakCount (cutSize m δ)+1 ≤ 2*tower (h+9) by have := hb 9;omega)
  have hM : (m:ℝ) ≤ tower (h+9) := Nat.cast_le.mpr (hm'.trans (tower_mono (by omega)))
  have ha := mul_le_mul hK' hM (Nat.cast_nonneg _) (by positivity)
  have hc := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hn) (pow_nonneg hδ.le 3)
  have he : 2000 * (tower (h+9):ℝ)^2 ≤ δ^3 * tower (h+11) := cube_budget hδ (hb 9) (ht' 9)
  change 100 * ((weakCount (cutSize m δ):ℝ)+1)*m / δ^3 ≤ n
  rw [div_le_iff₀ (by positivity)]
  linarith only [ha,hc,he,sq_nonneg (tower (h+9):ℝ)]
end V2

#print axioms V2.quota_ceiling
#print axioms V2.weak_ceiling
#print axioms V2.cut_ceiling
#print axioms V2.order_ceiling
end
end RegularityTowerHeight
