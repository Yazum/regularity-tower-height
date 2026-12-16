import Papers.RegularityTowerHeight.Dimensions
import Papers.RegularityTowerHeight.LastLabel

/- v2 §4.2. The true tower height before and after multiplying the parameters by ten. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {θ : ℝ} {D : Scales (10^4*θ)} {L V m : ℕ}
open Real
namespace Dimensions
variable (h : Dimensions D L V m)
include h

theorem depth_lower : 1/10^52 * scale θ ≤ (V:ℝ)*L := by
  have ht := h.small.pos
  have hl : 0 < Real.log (1/θ) := by linarith only [h.small.log]
  have hr := h.pos.1
  have hp := h.pos.2.1
  have hx : 1/2 ≤ (L:ℝ)*(10^20*(3*Real.log (1/θ))*Real.sqrt θ) := by
    refine h.Llo.trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.log (by norm_num)) (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
  have hy := mul_le_mul h.Vlo hx (by norm_num) (by positivity)
  rw [scale_identity ht,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  linarith only [hy]

theorem height_lower {k : ℕ} (hk : cutoff (widths θ (V*(L+1))) < k) :
    1/10^53 * scale θ ≤ (lgStar k:ℝ) := by
  have hx := height_from_cutoff h.small.small hk
  push_cast at hx
  have hv : (1:ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V from h.pos.2.1)
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L from h.pos.1)
  linarith only [hx,h.depth_lower,hv,mul_le_mul hv hl zero_le_one (Nat.cast_nonneg _)]

theorem cutoff_pos : 0 < cutoff (widths θ (V*(L+1))) := by
  exact (tower_lower 0).trans_le (h.small.small.cutoff_height
    (show 1 ≤ V*(L+1) from Nat.mul_pos h.pos.2.1 (Nat.succ_pos _)))

end Dimensions

theorem scale_ten {δ : ℝ} (hd : 0 < δ) (h : CommonSmall (10*δ)) :
    scale δ ≤ 10^5 * scale (10*δ) := by
  have ht := h.pos
  have hl : 0 < Real.log (1/(10*δ)) := by linarith only [h.log]
  have hx := Real.log_le_log (by positivity : 0 < 1/(10*δ))
    (one_div_le_one_div_of_le hd (by linarith : δ ≤ 10*δ))
  have hy := hl.trans_le hx
  have hs : Real.sqrt (10*δ) ≤ 10*Real.sqrt δ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt ht.le,mul_pow,Real.sq_sqrt hd.le]
    linarith
  rw [scale_identity hd,scale_identity ht,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hu := mul_le_mul hs hx hl.le (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ δ^4 by positivity)]
end V2

#print axioms V2.Dimensions.depth_lower
#print axioms V2.Dimensions.height_lower
#print axioms V2.Dimensions.cutoff_pos
#print axioms V2.scale_ten
end
end RegularityTowerHeight
