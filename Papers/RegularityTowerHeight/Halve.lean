import Papers.RegularityTowerHeight.AlternatingUpper

/- v2 §5.1. Halve all four parameters at once, including the exceptional budget. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {p : Params}

def halve (p : Params) : Params := ⟨p.u/2,p.v/2,p.b/2,p.ε/2⟩

theorem halve_bounds (h : 0 < p.lo) :
    p.lo/2 ≤ (halve p).lo ∧ (halve p).lo ≤ (halve p).hi ∧
    (halve p).hi ≤ p.hi := by
  obtain ⟨hu,hv,hb,he⟩ := params_bounds p
  have ⟨h1,h2⟩ := (params_bounds (halve p)).1
  refine ⟨?_,h1.trans h2,?_⟩
  · change p.lo/2 ≤ min (min (p.u/2) (p.v/2)) (min (p.b/2) (p.ε/2))
    simp only [le_min_iff]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · change max (max (p.u/2) (p.v/2)) (max (p.b/2) (p.ε/2)) ≤ p.hi
    simp only [max_le_iff]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem halve_small (h : p.small (1/1000)) : (halve p).small 1 := by
  obtain ⟨h1,h2,h3⟩ := halve_bounds h.1
  have hp := h.1
  have hq : 0 < (halve p).lo := lt_of_lt_of_le (by positivity) h1
  have hz := h3.trans h.2.1
  have hl : 0 ≤ Real.log (1/(halve p).lo) :=
    Real.log_nonneg ((le_div_iff₀ hq).mpr (by linarith))
  have ht : Real.log (1/(halve p).lo) ≤ 1 + Real.log (1/p.lo) := by
    have hl' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have hr := Real.log_le_log (by positivity : 0 < 1/(halve p).lo)
      (show 1/(halve p).lo ≤ 2*(1/p.lo) by
        rw [← mul_div_assoc,div_le_div_iff₀ hq hp]
        linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at hr
    linarith only [hl',hr]
  have hu := pow_le_pow_left₀ hl ht 2
  have he : Real.log (1/(halve p).lo)^2 ≤ 2 + 2*Real.log (1/p.lo)^2 := by
    nlinarith only [hu,sq_nonneg (1-Real.log (1/p.lo))]
  refine ⟨hq,by linarith,?_⟩
  have hh := hp.trans_le (params_bounds p).1.1 |>.trans_le (params_bounds p).1.2
  exact (mul_le_mul h3 he (sq_nonneg _) hh.le).trans (by linarith only [h.2.1,h.2.2])

theorem halve_rate (p : Params) : (halve p).rate = 16 * p.rate := by
  have ht : max (p.u/2) (p.v/2) = max p.u p.v / 2 := by
    rcases le_total p.u p.v with h | h
    · rw [max_eq_right (by linarith : p.u/2 ≤ p.v/2),max_eq_right h]
    · rw [max_eq_left (by linarith : p.v/2 ≤ p.u/2),max_eq_left h]
  simp only [Params.rate,halve,ht]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem half_budget (h : p.small (1/1000)) :
    5 ≤ tower (7*rounds (halve p)) ∧
    1000 ≤ (halve p).lo^3 * tower (7*rounds (halve p)) ∧
    ((7*rounds (halve p)+11:ℕ):ℝ) ≤ 700000*p.rate := by
  have hq := halve_small h
  have ha := tower_mono (show rounds (halve p) ≤ 7*rounds (halve p) by omega)
  obtain ⟨hh,ht⟩ := stage_base hq
  have hr := (round_bounds hq).2
  rw [halve_rate] at hr
  have h₁ := (rate_bounds (h.mono (by norm_num : (1:ℝ)/1000 ≤ 1))).1
  exact ⟨hh.trans ha,ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha)
    (pow_nonneg hq.1.le 3)),by push_cast;linarith only [hr,h₁]⟩
end Measured
end V2

#print axioms V2.Measured.halve_small
#print axioms V2.Measured.halve_rate
#print axioms V2.Measured.half_budget
end
end RegularityTowerHeight
