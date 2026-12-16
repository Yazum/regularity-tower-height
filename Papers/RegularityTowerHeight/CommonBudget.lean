import Papers.RegularityTowerHeight.Dimensions
import Papers.RegularityTowerHeight.CommonIteration

/- v2 §4.1. The residue and total site budgets for the common construction. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {θ : ℝ} {D : Scales (10^4*θ)} {L V m : ℕ}

namespace Dimensions
variable (h : Dimensions D L V m)
include h

theorem reset_budget (c : Fin m) :
    (Fintype.card (Residue V c):ℝ)*θ^3 ≤ 1/10^20 := by
  let n := (Fintype.card (Residue V c):ℝ)
  have ht := h.small.pos
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hm : n * m ≤ (V:ℝ)+m := residue_bound c
  have ha := mul_le_mul_of_nonneg_left h.mlo (show 0 ≤ n * θ^3 by positivity)
  have hb := mul_le_mul_of_nonneg_right hm (show 0 ≤ θ^4 by positivity)
  have hc := mul_le_mul_of_nonneg_right h.mhi (show 0 ≤ θ^3 by positivity)
  have hd : θ^3 ≤ θ := by
    simpa using pow_le_pow_of_le_one ht.le h.small.small.one (show 1 ≤ 3 by decide)
  change n * θ^3 ≤ _
  linarith only [ha,hb,hc,hd,h.small.le,h.Vhi]

theorem reset_count (c : Fin m) : (Fintype.card (Residue V c):ℝ)*θ^5 ≤ 1 := by
  have he := pow_le_pow_of_le_one h.small.pos.le h.small.small.one (show 3 ≤ 5 by decide)
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
    ((h.reset_budget c).trans (by norm_num))

theorem reset_variance (c : Fin m) :
    (20*θ)^2*(Fintype.card (Residue V c):ℝ)*pulse θ ≤ 1/10^6 := by
  unfold pulse
  linarith only [h.reset_budget c]

theorem sizes : 2*Fintype.card (Zone L D.r m) ≤ siteCount θ := by
  have hs : θ^100 ≤ θ := by
    simpa using pow_le_pow_of_le_one h.small.pos.le h.small.small.one (show 1 ≤ 100 by decide)
  have hx : θ ≤ Real.sqrt θ := by
    nlinarith [h.small.pos,Real.sq_sqrt h.small.pos.le,Real.sqrt_nonneg θ,h.small.small.one]
  have hh := mul_le_mul_of_nonneg_left (hs.trans hx)
    (show 0 ≤ (L:ℝ)*D.r by positivity)
  have hb := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m)
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_of_mul_le_mul_left _ (pow_pos h.small.pos 100)
  unfold Zone
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  push_cast
  linarith only [hh,hb,h.mhi,h.budget,h.small.small.site_lower]

end Dimensions
end V2

#print axioms V2.Dimensions.reset_count
#print axioms V2.Dimensions.reset_variance
#print axioms V2.Dimensions.sizes
end
end RegularityTowerHeight
