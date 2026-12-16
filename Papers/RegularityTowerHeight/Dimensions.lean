import Papers.RegularityTowerHeight.CountScales
import Papers.RegularityTowerHeight.ResidueSize

/- v2 §4.1. Choose the three integer parameters by the indicated floors, with c₀ = 10⁻²⁰ and c₁ = 10⁻³⁰. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Real
variable {θ : ℝ} {D : Scales (10^4*θ)} {L V m : ℕ}

structure Dimensions (D : Scales (10^4*θ)) (L V m : ℕ) : Prop where
  small : CommonSmall θ
  log : (D.r:ℝ) ≤ 3*Real.log (1/θ)
  Llo : 1/2 ≤ (L:ℝ)*(10^20*D.r*Real.sqrt θ)
  Lhi : (L:ℝ)*(10^20*D.r*Real.sqrt θ) ≤ 1
  Vlo : 1/2 ≤ (V:ℝ)*(10^30*θ^4)
  Vhi : (V:ℝ)*(10^30*θ^4) ≤ 1
  mlo : 1/2 ≤ (m:ℝ)*(16*10^6*θ)
  mhi : (m:ℝ)*(16*10^6*θ) ≤ 1

theorem CommonSmall.dimensions (h : CommonSmall θ) :
    ∃ (D : Scales (10^4*θ)) (L V m : ℕ), Dimensions D L V m := by
  obtain ⟨D,_,hd⟩ := h.scales
  have ht := h.pos
  have hr := D.count
  have hlog : Real.log (1/θ) * Real.sqrt θ ≤ 1/10^25 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt ht.le]
    linarith only [h.mixed]
  have hu : 10^20 * (D.r:ℝ) * Real.sqrt θ ≤ 1/2 := by
    linarith only [hlog,mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg θ)]
  have hv : 10^30*θ^4 ≤ 1/2 := by
    have h4 := pow_le_pow_of_le_one ht.le h.small.one (by decide : 1 ≤ 4)
    rw [pow_one] at h4
    linarith only [h4,h.le]
  obtain ⟨h₁,h₂⟩ := floor_window (by positivity) hu
  obtain ⟨h₃,h₄⟩ := floor_window (by positivity) hv
  obtain ⟨h₅,h₆⟩ := floor_window (x := 16*10^6*θ) (by positivity) (by linarith only [h.le])
  exact ⟨D,_,_,_,h,hd,h₁,h₂,h₃,h₄,h₅,h₆⟩

namespace Dimensions
variable (h : Dimensions D L V m)
include h

theorem pos : 0 < L ∧ 0 < V ∧ 0 < m := by
  refine ⟨Nat.pos_of_ne_zero (fun he => ?_),Nat.pos_of_ne_zero (fun he => ?_),
    Nat.pos_of_ne_zero (fun he => ?_)⟩
  · have := h.Llo
    norm_num [he] at this
  · have := h.Vlo
    norm_num [he] at this
  have := h.mlo
  norm_num [he] at this

theorem budget : ((L:ℝ)*D.r) * Real.sqrt θ ≤ 1/10^20 := by
  linarith only [h.Lhi]

theorem ordinary_count : (V:ℝ)*θ^5 ≤ 1 := by
  have he := pow_le_pow_of_le_one h.small.pos.le h.small.small.one (show 4 ≤ 5 by decide)
  linarith only [h.Vhi,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) V)]

theorem ordinary_var : (20*θ)^2 * (V:ℝ) * (10^4*θ)^2 ≤ 1/10^6 := by
  linarith only [h.Vhi]

end Dimensions
end V2

#print axioms V2.CommonSmall.dimensions
#print axioms V2.Dimensions.budget
#print axioms V2.Dimensions.ordinary_count
#print axioms V2.Dimensions.ordinary_var
end
end RegularityTowerHeight
