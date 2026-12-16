import Papers.RegularityTowerHeight.Shores
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/- v2 §1.1. Four arbitrary fixed positive real powers satisfy the joint smallness hypothesis. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Shores Filter Topology Real

def powers (a b c d t : ℝ) : Params := ⟨t^a,t^b,t^c,t^d⟩

theorem fixed_powers {a b c d r : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hr : 0 < r) : ∀ᶠ t : ℝ in 𝓝[>] 0, (powers a b c d t).small r := by
  let s := min (min a b) (min c d)
  let w := max (max a b) (max c d)
  have hs : 0 < s := lt_min (lt_min ha hb) (lt_min hc hd)
  have ht : Tendsto (fun t : ℝ => t^s) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_rpow_const hs.le).continuousAt (x := (0:ℝ))
    simpa only [ContinuousWithinAt,Real.zero_rpow hs.ne'] using h.continuousWithinAt (s := Set.Ioi 0)
  have hu : Tendsto (fun t : ℝ => (w * (log t * t^(s/2)))^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_log_mul_rpow_nhdsGT_zero (half_pos hs)).const_mul w).pow 2
  filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    (gt_mem_nhds zero_lt_one),ht.eventually (gt_mem_nhds hr),hu.eventually (gt_mem_nhds hr)]
    with t ht₀ ht₁ h₁ h₂
  have hx : 0 < t := ht₀
  have hy : t ≤ 1 := (show t < 1 from ht₁).le
  have htmax (i j : ℝ) : max (t^i) (t^j) = t^(min i j) := by
    rcases le_total i j with h|h
    · rw [min_eq_left h,max_eq_left (rpow_le_rpow_of_exponent_ge hx hy h)]
    rw [min_eq_right h,max_eq_right (rpow_le_rpow_of_exponent_ge hx hy h)]
  have htmin (i j : ℝ) : min (t^i) (t^j) = t^(max i j) := by
    rcases le_total i j with h|h
    · rw [max_eq_right h,min_eq_right (rpow_le_rpow_of_exponent_ge hx hy h)]
    rw [max_eq_left h,min_eq_left (rpow_le_rpow_of_exponent_ge hx hy h)]
  simp only [Params.small,Params.hi,Params.lo,powers,htmax,htmin]
  refine ⟨by positivity,(show t^s < r from h₁).le,?_⟩
  change t^s * log (1/t^w)^2 ≤ r
  rw [one_div,Real.log_inv,Real.log_rpow hx]
  refine le_trans ?_ (show (w * (log t * t^(s/2)))^2 < r from h₂).le
  have he : (t^(s/2))^2 = t^s := by rw [sq,← Real.rpow_add hx,add_halves]
  rw [mul_pow w,mul_pow (log t),he]
  exact le_of_eq (by ring)
end V2

#print axioms V2.fixed_powers
end
end RegularityTowerHeight
