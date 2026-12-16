import Papers.RegularityTowerHeight.CountScales

/- v2 §§4–5. A single absolute positive threshold for both the original and enlarged parameters. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Real
variable {δ θ : ℝ}

theorem common_small_of_log (ht : 0 < θ) (hl : (10:ℝ)^30 ≤ log (1/θ)) :
    CommonSmall θ := by
  let y := log (1/θ)
  have hy : 0 < y := by unfold y; linarith
  have h₂ : (10:ℝ)^60 ≤ y^2 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^30) hl 2
    unfold y
    linarith
  have h₄ := pow_div_factorial_le_exp y hy.le 4
  rw [show (Nat.factorial 4:ℝ) = 24 by norm_num [Nat.factorial],
    show exp y = 1/θ from exp_log (by positivity)] at h₄
  have he : 10^50*y^2 ≤ 1/θ := by
    linarith only [h₄,mul_le_mul_of_nonneg_right h₂ (sq_nonneg y),sq_nonneg y]
  have hθ := (le_div_iff₀ ht).mp he
  refine ⟨ht,?_,by linarith only [hl],?_⟩
  · linarith only [hθ,mul_le_mul_of_nonneg_right h₂ ht.le,ht]
  change θ*y^2 ≤ _
  linarith only [hθ]

def commonThreshold := 1 / (10 * exp (10^30))

theorem commonThreshold_pos : 0 < commonThreshold := by
  unfold commonThreshold
  positivity

theorem threshold_log (hd : 0 < δ) (hs : δ ≤ commonThreshold) :
    (10:ℝ)^30 ≤ log (1/(10*δ)) := by
  rw [← exp_le_exp,exp_log (by positivity : 0 < 1/(10*δ)),le_div_iff₀ (by positivity)]
  unfold commonThreshold at hs
  linarith only [(le_div_iff₀ (by positivity)).mp hs]

theorem small_ten (hd : 0 < δ) (hs : δ ≤ commonThreshold) :
    CommonSmall (10*δ) :=
  common_small_of_log (by positivity) (threshold_log hd hs)

theorem small_one (hd : 0 < δ) (hs : δ ≤ commonThreshold) : CommonSmall δ :=
  common_small_of_log hd ((threshold_log hd hs).trans
    (log_le_log (by positivity) (one_div_le_one_div_of_le hd (by linarith))))
end V2

#print axioms V2.commonThreshold_pos
#print axioms V2.small_one
#print axioms V2.small_ten
end
end RegularityTowerHeight
