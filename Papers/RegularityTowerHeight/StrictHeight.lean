import Papers.RegularityTowerHeight.CommonThreshold

/- v2 (1.1). An arbitrary prescribed multiplicative gap holds throughout a punctured interval. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Real
variable {δ : ℝ}

theorem log_gap (A : ℝ) (hd : 0 < δ) (hy : 6*A^2 < Real.log (1/δ)) :
    A * Real.sqrt δ * Real.log (1/δ) < 1 := by
  let y := Real.log (1/δ)
  have hp : 0 < y := lt_of_le_of_lt (by positivity) hy
  have he := pow_div_factorial_le_exp y hp.le 3
  rw [show (Nat.factorial 3:ℝ) = 6 by norm_num [Nat.factorial],
    show exp y = 1/δ from exp_log (by positivity)] at he
  have hl : 6*A^2 < y := hy
  have hs : A^2*y^2 < 1/δ := by
    linarith only [he,mul_lt_mul_of_pos_right hl (sq_pos_of_pos hp)]
  by_contra! hn
  have hh := pow_le_pow_left₀ zero_le_one hn 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hd.le] at hh
  change 1^2 ≤ A^2*δ*y^2 at hh
  linarith only [hh,(lt_div_iff₀ hd).mp hs]

theorem height_gap (K : ℝ) :
    ∃ e : ℝ, 0 < e ∧ e ≤ commonThreshold ∧ ∀ δ, 0 < δ → δ ≤ e →
      K*(700000*(1/δ^4)) < 1/10^58 * scale δ := by
  let a := K * (700000*10^58)
  refine ⟨min commonThreshold (1/exp (6*a^2+1)),lt_min commonThreshold_pos (by positivity),
    min_le_left _ _,fun d hd hs => ?_⟩
  have hu := (le_div_iff₀ (by positivity)).mp (le_min_iff.mp hs).2
  have hy : 6*a^2 < Real.log (1/d) := by
    refine lt_of_lt_of_le (lt_add_one _) ?_
    rw [← exp_le_exp,exp_log (by positivity : 0 < 1/d),le_div_iff₀ hd,mul_comm]
    exact hu
  have hl : 0 < Real.log (1/d) := lt_of_le_of_lt (by positivity) hy
  have ht := log_gap a hd hy
  rw [scale_identity hd]
  field_simp
  unfold a at ht
  linarith only [ht]
end V2

#print axioms V2.log_gap
#print axioms V2.height_gap
end
end RegularityTowerHeight
