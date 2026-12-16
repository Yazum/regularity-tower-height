import Papers.RegularityTowerHeight.Height

/- Choose r=floor(log(1/δ)/6) and L=ceil(1/(r sqrt δ)). These choices keep
all dyadic levels, including integer truncation, and balance the two costs. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {δ : ℝ} {r : ℕ}

theorem level_capacity (hδ : 0 < δ) (hr : 6 * (r:ℝ) ≤ Real.log (1/δ)) :
    (2 * (2:ℝ)^r) * ((r:ℝ) * Real.sqrt δ) ≤ 1 := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 r
  rw [← Real.exp_nat_mul,mul_one] at hp
  have h0 : 2*(r:ℝ) ≤ Real.exp (2*r) := by linarith [Real.add_one_le_exp (2*r)]
  have he : 2 * (2:ℝ)^r * (r:ℝ) ≤ Real.exp (3*r) := by
    rw [show 3*(r:ℝ) = 2*r + r by ring, Real.exp_add]
    exact le_trans (le_of_eq (by ring) :
      2 * (2:ℝ)^r * r ≤ 2*r * (2:ℝ)^r)
        (mul_le_mul h0 hp (by positivity) (Real.exp_pos _).le)
  have hs : (Real.exp (3*(r:ℝ)))^2 ≤ 1/δ := by
    rw [sq,← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith : 3*(r:ℝ) + 3*r ≤ Real.log (1/δ))).trans_eq
      (Real.exp_log (by positivity))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)).trans ?_
  have hu := mul_le_mul_of_nonneg_right hs hδ.le
  rw [div_mul_cancel₀ _ hδ.ne'] at hu
  have hsq : (Real.exp (3*(r:ℝ)) * Real.sqrt δ)^2 ≤ 1 := by
    rw [mul_pow,Real.sq_sqrt hδ.le];exact hu
  nlinarith only [hsq,sq_nonneg (Real.exp (3*(r:ℝ)) * Real.sqrt δ - 1)]

theorem choose_window (hδ : 0 < δ) (hlog : 12 ≤ Real.log (1/δ)) :
    ∃ L r : ℕ, 0 < r ∧ 2*2^r ≤ L ∧ 1 ≤ δ*((L:ℝ)*r)^2 ∧
      (L:ℝ)*Real.sqrt δ * Real.log (1/δ) ≤ 24 := by
  let r := ⌊Real.log (1/δ) / 6⌋₊
  have hr : 6*(r:ℝ) ≤ Real.log (1/δ) := by
    have h := Nat.floor_le (by linarith : 0 ≤ Real.log (1/δ) / 6)
    unfold r;linarith only [h]
  have hr' : Real.log (1/δ) ≤ 12*(r:ℝ) := by
    unfold r
    linarith only [Nat.lt_floor_add_one (Real.log (1/δ) / 6),hlog]
  have hr0 : 0 < (r:ℝ) := by linarith
  have ha : 0 < (r:ℝ) * Real.sqrt δ := by positivity
  let L := ⌈1/((r:ℝ)*Real.sqrt δ)⌉₊
  have h := level_capacity hδ hr
  have ht := (le_div_iff₀ ha).mpr h
  have h2 : 1 ≤ (2:ℝ)*2^r := one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ (by norm_num))
  have hL : (2:ℝ)*2^r ≤ L := ht.trans (Nat.le_ceil _)
  have hL' : (L:ℝ) ≤ 2/((r:ℝ)*Real.sqrt δ) := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/((r:ℝ)*Real.sqrt δ))).le.trans ?_
    rw [show (2:ℝ) = 1+1 by norm_num,add_div]
    exact add_le_add le_rfl (h2.trans ht)
  refine ⟨L,r,by exact_mod_cast hr0,by exact_mod_cast hL,?_,?_⟩
  · have h₁ : 1 ≤ (L:ℝ) * ((r:ℝ)*Real.sqrt δ) := (div_le_iff₀ ha).mp (Nat.le_ceil _)
    have h₂ := one_le_pow₀ h₁ (n := 2)
    rw [← mul_assoc,mul_pow,Real.sq_sqrt hδ.le,mul_comm] at h₂
    exact h₂
  · have h₁ := (le_div_iff₀ ha).mp hL'
    have h₂ := mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ (L:ℝ)*Real.sqrt δ)
    linarith only [h₁,h₂]

#print axioms level_capacity
#print axioms choose_window
end
end RegularityTowerHeight
