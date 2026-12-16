import Papers.RegularityTowerHeight.ShoreParameters

/- §2.1. Use the larger threshold on the row side. The intermediate
set version does not yet assert fractional regularity on an atomic space. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores

variable {p : Params}

theorem row_budget (h : p.small 1) (hv : p.v ≤ p.u) :
    1 < (rounds p:ℝ) * rowRate p := by
  obtain ⟨hu,_,hb,he⟩ := params_bounds p
  have h0 := mul_pos (mul_pos (h.1.trans_le hb.1) (pow_pos (h.1.trans_le he.1) 2))
    (h.1.trans_le hu.1)
  have ht := (round_bounds h).1
  rw [Params.rate,max_eq_left hv,← mul_div_assoc,mul_one,div_le_iff₀ h0] at ht
  unfold rowRate
  linarith only [ht]

theorem small_swap (h : p.small 1) : p.swap.small 1 := by
  simpa only [Params.small,Params.lo,Params.hi,Params.swap,min_comm p.v p.u,max_comm p.v p.u]
    using h

theorem rounds_swap (p : Params) : rounds p.swap = rounds p := by
  simp only [rounds,Params.rate,Params.swap,max_comm p.v p.u]

theorem tall (h : p.small 1) : 5 ≤ tower (rounds p) := by
  have ht : (5:ℝ) ≤ rounds p := by linarith only [(rate_bounds h).1,(round_bounds h).1]
  exact (show 5 ≤ rounds p by exact_mod_cast ht).trans (tower_lower _).le

universe i j

theorem large_rows (h : p.small 1) (hv : p.v ≤ p.u) :
    Universal.{i,j} p (tower (7 * rounds p)) := by
  intro X Y a b μ ν im iv W hw hb
  obtain ⟨hu,hv',_,he⟩ := params_bounds p
  rw [show 7*rounds p = rounds p + 6*rounds p by omega]
  exact upper_rows μ ν (W := W) ⟨hw,hb⟩ (h.1.trans_le hu.1)
    (h.1.trans_le hv'.1) (h.1.trans_le he.1) (col_budget h) (tall h) le_rfl
    (rounds p) (row_budget h hv)

/-- Ordinary measurable sets, before passing to all fractional tests. -/
theorem set_upper (h : p.small 1) :
    Universal.{i,j} p (tower (7 * rounds p)) := by
  rcases le_total p.v p.u with h1 | h1
  · exact large_rows h h1
  intro X Y a b μ ν im iv W hw hb
  have hf := Kernel.flip (W := W) ⟨hw,hb⟩
  have hr := large_rows.{j,i} (small_swap h) h1
  rw [rounds_swap] at hr
  obtain ⟨m,hm,n,hn,P,Q,hq⟩ := hr Y X ν μ _ hf.meas hf.bounds
  rw [weight_swap] at hq
  exact ⟨n,hn,m,hm,Q,P,hq⟩

end Shores

#print axioms Shores.large_rows
#print axioms Shores.set_upper
end
end RegularityTowerHeight
