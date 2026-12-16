import Papers.RegularityTowerHeight.CommonBudget

/- v2 §4.1. Realize the table and sign layout with every requirement satisfied. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {θ : ℝ} {D : Scales (10^4*θ)} {L V m : ℕ}
open Layout
namespace Dimensions
variable (h : Dimensions D L V m)
include h

theorem intensity_budget :
    2*(∑ z : Zone L D.r m, intensity θ z) ≤ 1/4 := by
  have hL := h.pos.1
  have hr := D.count
  have hx : ((L:ℝ)*D.r)*ordDensity L D.r = 1/16 := by
    unfold ordDensity
    field_simp
  rw [Fintype.sum_sum_type]
  simp only [intensity,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul]
  linarith only [hx,h.mhi]

theorem layout : ∃ F : Layout θ L V m, F.Ready := by
  have ht := h.small.pos
  have hb : ∀ z : Zone L D.r m, 0 ≤ intensity θ z := by
    rintro (z|c)
    · change 0 ≤ ordDensity L D.r
      unfold ordDensity
      positivity
    change 0 ≤ 10^6*θ
    positivity
  obtain ⟨A,hA⟩ := symmetric_sites h.small.small.site_budget h.sizes (intensity θ) hb
    (h.intensity_budget.trans (by norm_num))
  obtain ⟨B,hB⟩ := choose_ordinary D h.small.small (V*(L+1))
  obtain ⟨R,hR⟩ := choose_resets h.small.small le_rfl h.small.tiny.test (V*(L+1))
  exact ⟨⟨D,B,R,A⟩,h.small.small,h.small.tiny.test,h.pos.1,h.budget,hB,hR,hA,
    h.ordinary_count,h.ordinary_var,h.reset_count,h.reset_variance⟩

end Dimensions
end V2

#print axioms V2.Dimensions.intensity_budget
#print axioms V2.Dimensions.layout
end
end RegularityTowerHeight
