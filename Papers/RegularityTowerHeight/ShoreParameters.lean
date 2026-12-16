import Papers.RegularityTowerHeight.ShoreIteration

/- §2.1. One absolute choice handles the joint regime. The initial tower
top dominates the number of cleaning steps even at the smaller threshold. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores

variable {p : Params}

theorem params_bounds (p : Params) :
    (p.lo ≤ p.u ∧ p.u ≤ p.hi) ∧ (p.lo ≤ p.v ∧ p.v ≤ p.hi) ∧
    (p.lo ≤ p.b ∧ p.b ≤ p.hi) ∧ (p.lo ≤ p.ε ∧ p.ε ≤ p.hi) := by
  unfold Params.lo Params.hi
  exact ⟨⟨(min_le_left _ _).trans (min_le_left _ _),
      (le_max_left _ _).trans (le_max_left _ _)⟩,
    ⟨(min_le_left _ _).trans (min_le_right _ _),
      (le_max_right _ _).trans (le_max_left _ _)⟩,
    ⟨(min_le_right _ _).trans (min_le_left _ _),
      (le_max_left _ _).trans (le_max_right _ _)⟩,
    ⟨(min_le_right _ _).trans (min_le_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩⟩

theorem rate_bounds (h : p.small 1) :
    1 ≤ p.rate ∧ Real.log (1/p.lo) ≤ p.rate := by
  obtain ⟨hu,hv,hb,he⟩ := params_bounds p
  have hm := hu.1.trans (le_max_left p.u p.v)
  have he0 := h.1.trans_le he.1
  have hb0 := h.1.trans_le hb.1
  have hm0 := h.1.trans_le hm
  have hE := pow_le_one₀ he0.le (he.2.trans h.2.1) (n := 2)
  have hM := (max_le hu.2 hv.2).trans h.2.1
  have hd := mul_pos (mul_pos hb0 (pow_pos he0 2)) hm0
  have hz : p.b * p.ε^2 * max p.u p.v ≤ p.hi :=
    ((mul_le_of_le_one_right (mul_nonneg hb0.le (sq_nonneg _)) hM).trans
      (mul_le_of_le_one_right hb0.le hE)).trans hb.2
  have h1 : 1 ≤ p.rate := by
    rw [Params.rate,le_div_iff₀ hd,one_mul]
    exact hz.trans h.2.1
  have h2 : Real.log (1/p.lo)^2 ≤ p.rate := by
    rw [Params.rate,le_div_iff₀ hd,mul_comm]
    exact (mul_le_mul_of_nonneg_right hz (sq_nonneg _)).trans h.2.2
  exact ⟨h1,by nlinarith only [h1,h2,sq_nonneg (Real.log (1/p.lo) - 1)]⟩

def rounds (p : Params) := ⌈128*p.rate⌉₊

theorem round_bounds (h : p.small 1) :
    128*p.rate ≤ rounds p ∧ (rounds p:ℝ) ≤ 129*p.rate := by
  have hp := (rate_bounds h).1
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by linarith : 0 ≤ 128*p.rate)).le.trans
    (by linarith)⟩

theorem power_tower (t : ℕ) : (2:ℝ)^t ≤ tower t := by
  cases t with
  | zero => simp [tower]
  | succ t =>
    rw [tower,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (tower_lower t)

theorem top_budget (h : p.small 1) :
    (2:ℝ)^40 ≤ p.lo^5 * tower (rounds p) := by
  obtain ⟨h1,hl⟩ := rate_bounds h
  have ht := (round_bounds h).1
  have he : 0 < p.lo := h.1
  have h40 : 40 ≤ rounds p := by
    exact_mod_cast (show (40:ℝ) ≤ rounds p by linarith)
  have hlog : (1:ℝ)/2 ≤ Real.log 2 := by
    have hz := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hz
    exact hz
  have hs : (1 / p.lo)^5 ≤ (2:ℝ)^(rounds p - 40) := by
    rw [← Real.exp_log (by positivity : 0 < (1/p.lo)^5),Real.log_pow]
    have hk : (5:ℕ) * Real.log (1 / p.lo) ≤ ((rounds p - 40 : ℕ):ℝ) * Real.log 2 := by
      have hy := mul_le_mul_of_nonneg_left hlog
        (Nat.cast_nonneg (α := ℝ) (rounds p-40))
      rw [Nat.cast_sub h40] at hy ⊢
      push_cast at hy ⊢
      linarith only [hy,h1,ht,hl]
    exact (Real.exp_le_exp.mpr hk).trans_eq
      (by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)])
  have hk := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2:ℝ)^40)
  rw [← pow_add,Nat.add_sub_of_le h40,div_pow,one_pow,← mul_div_assoc,mul_one] at hk
  rw [mul_comm,← div_le_iff₀ (by positivity)]
  exact hk.trans (power_tower _)

theorem col_budget (h : p.small 1) :
    1 < (tower (rounds p):ℝ) * colRate p := by
  obtain ⟨hu,hv,hb,he⟩ := params_bounds p
  have h0 := h.1
  have hl : p.lo^5 ≤ p.b*p.u*p.v*p.ε^2 := by
    rw [show p.lo^5 = p.lo*p.lo*p.lo*p.lo^2 by ring]
    exact mul_le_mul (mul_le_mul (mul_le_mul hb.1 hu.1 h0.le (h0.trans_le hb.1).le)
      hv.1 h0.le (mul_nonneg (h0.trans_le hb.1).le (h0.trans_le hu.1).le))
      (pow_le_pow_left₀ h0.le he.1 2) (sq_nonneg _)
      (mul_nonneg (mul_nonneg (h0.trans_le hb.1).le (h0.trans_le hu.1).le) (h0.trans_le hv.1).le)
  unfold colRate
  linarith only [top_budget h,mul_le_mul_of_nonneg_left hl
    (Nat.cast_nonneg (α := ℝ) (tower (rounds p)))]

end Shores

#print axioms Shores.rate_bounds
#print axioms Shores.top_budget
#print axioms Shores.col_budget
end
end RegularityTowerHeight
