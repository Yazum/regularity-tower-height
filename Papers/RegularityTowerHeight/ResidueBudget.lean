import Papers.RegularityTowerHeight.ResidueSize
import Papers.RegularityTowerHeight.TinyWords
import Papers.RegularityTowerHeight.ResidueBody

/- v2 §3.5. A common numerical constant for the depth, number of terms and variance per residue. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {θ a b ε : ℝ}

theorem depth_budget (ha : 0 < a) (hb : 0 < b) (he : 0 < ε) :
    (depth a b ε:ℝ)*(b*ε^2*a) ≤ 1/10^30 := by
  apply (le_div_iff₀ (by positivity : 0 < b*ε^2*a)).mp
  rw [depth,mul_one_div]
  exact Nat.floor_le (by positivity)

namespace Tiny
variable (h : Tiny θ a b ε)
include h

theorem depth_count : (depth a b ε:ℝ)*θ^5 ≤ 1 := by
  have ht := h.small.pos
  have hs : θ^5 ≤ b*ε^2*a := by
    calc
      _ ≤ θ*θ^2*θ := by
        linarith only [pow_le_pow_of_le_one ht.le h.small.one (by decide : 4 ≤ 5)]
      _ ≤ _ := by
        have h₁ := h.bad
        have h₂ := h.le
        have h₃ := h.size
        have hb := ht.trans_le h₁
        gcongr
  have hd := depth_budget (ht.trans_le h.size) (ht.trans_le h.bad) h.tolerance
  exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans (hd.trans (by norm_num))

theorem usage (c : Fin (regions b)) :
    (20*ε)^2*(Fintype.card (Residue (depth a b ε) c):ℝ)*pulse a ≤ 1/10^6 := by
  have ha := h.small.pos.trans_le h.size
  have hb := h.small.pos.trans_le h.bad
  have he := h.tolerance
  obtain ⟨h₁,h₂⟩ := regions_bounds hb h.bad'
  have hd := depth_budget ha hb he
  have hs := mul_le_mul_of_nonneg_right (residue_bound (H := depth a b ε) c)
    (show 0 ≤ b*ε^2*a by positivity)
  have hm := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (Fintype.card (Residue (depth a b ε) c):ℝ)*ε^2*a by positivity)
  have ht := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ (sq_nonneg ε)) ha.le
  have hx := mul_le_mul (pow_le_pow_left₀ he.le h.error' 2) h.size' ha.le (by positivity)
  unfold pulse
  linarith only [hs,hm,ht,hx,hd]

theorem residue_data :
    ∃ A : Fin (siteCount θ) → Fin (siteCount θ) → Fin (regions b),
    ∃ D : ResetFamily θ (depth a b ε), ResidueData A D a b ε := by
  obtain ⟨hm,hs,hb⟩ := regions_valid h.small h.bad h.bad'
  obtain ⟨A,hA⟩ := residue_sites h.small.site_budget hm hs
  obtain ⟨D,hD⟩ := choose_resets h.small h.size h.test (depth a b ε)
  refine ⟨A,D,h.toResetParams,regions_even _,hb,hA,hD,fun c => ?_,h.usage⟩
  have hn : Fintype.card (Residue (depth a b ε) c) ≤ depth a b ε := by
    simpa using Fintype.card_le_of_injective
      (Subtype.val : Residue (depth a b ε) c → Fin (depth a b ε)) Subtype.val_injective
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
    (pow_nonneg h.small.pos.le 5)).trans h.depth_count

end Tiny
end V2

#print axioms V2.depth_budget
#print axioms V2.Tiny.depth_count
#print axioms V2.Tiny.usage
#print axioms V2.Tiny.residue_data
end
end RegularityTowerHeight
