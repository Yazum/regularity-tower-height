import Papers.RegularityTowerHeight.CommonScales
import Papers.RegularityTowerHeight.TinyWords

/- v2 §4. Both bounds on the number of scales, with an explicit small-parameter range. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Real
variable {θ : ℝ}

structure CommonSmall (θ : ℝ) : Prop where
  pos : 0 < θ
  le : θ ≤ 1/10^60
  log : 200 ≤ Real.log (1/θ)
  mixed : θ * Real.log (1/θ)^2 ≤ 1/10^50

theorem CommonSmall.small (h : CommonSmall θ) : Small θ :=
  ⟨h.pos,by linarith only [h.le]⟩

theorem CommonSmall.tiny (h : CommonSmall θ) : Tiny θ θ θ θ :=
  ⟨⟨h.small,le_rfl,le_rfl,by linarith only [h.le],h.pos,by linarith only [h.le]⟩,
    le_rfl,by linarith only [h.le],by linarith only [h.le],by linarith only [h.le],
    by linarith only [h.mixed]⟩

theorem CommonSmall.scales (h : CommonSmall θ) :
    ∃ D : Scales (10^4*θ), Real.log (1/θ)/2 ≤ D.r ∧ (D.r:ℝ) ≤ 3*Real.log (1/θ) := by
  have ht := h.pos
  obtain ⟨D,k,he,hk,hk',_⟩ := make_scales (show 0 < 10^4*θ by positivity)
    (by unfold charge;linarith only [h.le])
  have hx : (2:ℝ)^k ≤ 1/θ := by
    rw [le_div_iff₀ ht]
    unfold charge at hk
    linarith only [hk,mul_pos ht (pow_pos (by norm_num : (0:ℝ)<2) k)]
  have hy : 1/θ ≤ 10^10*(2:ℝ)^(k+1) := by
    rw [div_le_iff₀ ht]
    unfold charge at hk'
    linarith only [hk']
  have hu := Real.log_le_log (by positivity) hx
  have hl := Real.log_le_log (by positivity) hy
  rw [log_pow] at hu
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hl
  push_cast at hl
  have htwo : 1/2 ≤ Real.log 2 := by
    have ht' := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at ht'
    linarith
  have hl' := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num))
    (show 0 ≤ (k:ℝ)+1 by positivity)
  refine ⟨D,?_⟩
  rw [he]
  push_cast
  constructor
  · linarith only [hl,hl',log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num),h.log]
  linarith only [hu,mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) k),h.log]
end V2

#print axioms V2.CommonSmall.tiny
#print axioms V2.CommonSmall.scales
end
end RegularityTowerHeight
