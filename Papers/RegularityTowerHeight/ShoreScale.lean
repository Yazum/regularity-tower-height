import Papers.RegularityTowerHeight.ShoreSetUpper

/- §5.1. Absolute constants for the independent upper bounds. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores
variable {p : Params}

theorem Params.small.mono {r s : ℝ} (h : p.small r) (hrs : r ≤ s) :
    p.small s := ⟨h.1,h.2.1.trans hrs,h.2.2.trans hrs⟩

def shrink (p : Params) : Params := ⟨p.u/4,p.v/4,p.b/12,p.ε/4⟩

theorem shrink_bounds (h : 0 < p.lo) :
    p.lo/12 ≤ (shrink p).lo ∧ (shrink p).lo ≤ (shrink p).hi ∧
    (shrink p).hi ≤ p.hi := by
  obtain ⟨hu,hv,hb,he⟩ := params_bounds p
  have ⟨h1,h2⟩ := (params_bounds (shrink p)).1
  refine ⟨?_,h1.trans h2,?_⟩
  · change p.lo/12 ≤ min (min (p.u/4) (p.v/4)) (min (p.b/12) (p.ε/4))
    simp only [le_min_iff]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · change max (max (p.u/4) (p.v/4)) (max (p.b/12) (p.ε/4)) ≤ p.hi
    simp only [max_le_iff]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem shrink_small (h : p.small (1/1000)) : (shrink p).small 1 := by
  obtain ⟨h1,h2,h3⟩ := shrink_bounds h.1
  have hp := h.1
  have hq : 0 < (shrink p).lo := lt_of_lt_of_le (by positivity) h1
  have hz := h3.trans h.2.1
  have hl : 0 ≤ Real.log (1/(shrink p).lo) :=
    Real.log_nonneg ((le_div_iff₀ hq).mpr (by linarith))
  have ht : Real.log (1/(shrink p).lo) ≤ 11 + Real.log (1/p.lo) := by
    have hl' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)
    have hr := Real.log_le_log (by positivity : 0 < 1/(shrink p).lo)
      (show 1/(shrink p).lo ≤ 12*(1/p.lo) by
        rw [← mul_div_assoc,div_le_div_iff₀ hq hp]
        linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at hr
    linarith only [hl',hr]
  have hu := pow_le_pow_left₀ hl ht 2
  have he : Real.log (1/(shrink p).lo)^2 ≤ 242 + 2*Real.log (1/p.lo)^2 := by
    nlinarith only [hu,sq_nonneg (11-Real.log (1/p.lo))]
  refine ⟨hq,by linarith,?_⟩
  have hh := hp.trans_le (params_bounds p).1.1 |>.trans_le (params_bounds p).1.2
  exact (mul_le_mul h3 he (sq_nonneg _) hh.le).trans (by linarith only [h.2.1,h.2.2])

theorem shrink_rate (p : Params) : (shrink p).rate = 768 * p.rate := by
  have ht : max (p.u/4) (p.v/4) = max p.u p.v / 4 := by
    rcases le_total p.u p.v with h | h
    · rw [max_eq_right (by linarith : p.u/4 ≤ p.v/4),max_eq_right h]
    · rw [max_eq_left (by linarith : p.v/4 ≤ p.u/4),max_eq_left h]
  simp only [Params.rate,shrink,ht]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

def startHeight (p : Params) := 7 * rounds (shrink p) + rounds p

theorem start_bounds (h : p.small (1/1000)) :
    5 ≤ tower (startHeight p) ∧ 1000 ≤ (p.lo/12)^3 * tower (startHeight p) ∧
      ((startHeight p:ℝ)+11) ≤ 700000*p.rate := by
  have hp := h.mono (by norm_num : (1:ℝ)/1000 ≤ 1)
  have hg := tower_mono (show rounds p ≤ startHeight p by unfold startHeight;omega)
  refine ⟨(tall hp).trans hg,?_,?_⟩
  · have hu := (params_bounds p).1
    have hx := hu.1.trans (hu.2.trans hp.2.1)
    have hv : p.lo^5 ≤ p.lo^3 := pow_le_pow_of_le_one hp.1.le hx (by decide)
    have hh := mul_le_mul hv (Nat.cast_le (α := ℝ) |>.mpr hg)
      (Nat.cast_nonneg _) (pow_nonneg hp.1.le _)
    linarith only [hh,top_budget hp]
  · have hh := (round_bounds (shrink_small h)).2
    rw [shrink_rate] at hh
    unfold startHeight
    push_cast
    linarith only [hh,(round_bounds hp).2,(rate_bounds hp).1]

end Shores

#print axioms Shores.shrink_small
#print axioms Shores.shrink_rate
#print axioms Shores.start_bounds
end
end RegularityTowerHeight
