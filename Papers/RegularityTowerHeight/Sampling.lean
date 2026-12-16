import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/- Finite exponential moment method for the sampling steps.
We only need a uniform absolute constant in the exponent. -/
namespace RegularityTowerHeight
open Finset Real
noncomputable section

variable {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]

/-- A single outcome satisfies every test. Costs may be summed even though
different tests see the same outcome. -/
theorem exponential_choice (w : Ω → ℝ) (F : J → Ω → ℝ) (t T B : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x = 1)
    (ht : 0 ≤ t) (hb : ∀ j, ∑ x, w x * exp (t * F j x) ≤ B)
    (hc : (Fintype.card J : ℝ) * B < exp (t * T)) :
    ∃ x, ∀ j, F j x < T := by
  by_contra! h
  have lower (x : Ω) : exp (t*T) ≤ ∑ j, exp (t * F j x) := by
    obtain ⟨j,hj⟩ := h x
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj ht)).trans
      (single_le_sum (f := fun i => exp (t * F i x)) (fun i _ => (exp_pos _).le) (mem_univ j))
  apply hc.not_ge
  calc
    exp (t*T) = ∑ x, w x * exp (t*T) := by rw [← sum_mul,hm,one_mul]
    _ ≤ ∑ x, w x * ∑ j, exp (t * F j x) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (lower x) (hw x)
    _ = ∑ j, ∑ x, w x * exp (t * F j x) := by simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑ _j : J, B := sum_le_sum fun j _ => hb j
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem bounded_moment (w f : Ω → ℝ) {t : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x = 1) (hzero : ∑ x, w x * f x = 0)
    (hf : ∀ x, |f x| ≤ 1) (ht : |t| ≤ 1) :
    ∑ x, w x * exp (t * f x) ≤ exp (t^2) := by
  have aux (x : Ω) : exp (t*f x) ≤ (t^2+1) + t*f x := by
    have htx : |t*f x| ≤ |t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hf x)
    have hx := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (htx.trans ht))).2
    have hs := pow_le_pow_left₀ (abs_nonneg _) htx 2
    rw [sq_abs,sq_abs] at hs
    linarith only [hx,hs]
  calc
    _ ≤ ∑ x, w x * ((t^2+1) + t*f x) := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (aux x) (hw x)
    _ = t^2 + 1 := by
      simp_rw [mul_add, mul_left_comm (w _) t, sum_add_distrib, ← sum_mul, ← mul_sum]
      simp only [hm,hzero,one_mul,mul_zero,add_zero]
    _ ≤ _ := Real.add_one_le_exp _

variable [DecidableEq I]

def productLaw (w : I → Ω → ℝ) (a : I → Ω) := ∏ i, w i (a i)

theorem productLaw_sum (w : I → Ω → ℝ) (hm : ∀ i, ∑ x, w i x = 1) :
    ∑ a, productLaw w a = 1 := by
  unfold productLaw
  rw [← Fintype.prod_sum w]
  simp [hm]

theorem product_moment (w f : I → Ω → ℝ) {t : ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (hm : ∀ i, ∑ x, w i x = 1)
    (hzero : ∀ i, ∑ x, w i x * f i x = 0)
    (hf : ∀ i x, |f i x| ≤ 1) (ht : |t| ≤ 1) :
    ∑ a, productLaw w a * exp (t * ∑ i, f i (a i)) ≤ exp (Fintype.card I * t^2) := by
  calc
    _ = ∏ i, ∑ x, w i x * exp (t * f i x) := by
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum, exp_sum, prod_mul_distrib]
      rfl
    _ ≤ ∏ _i : I, exp (t^2) := prod_le_prod
      (fun i _ => sum_nonneg fun x _ => mul_nonneg (hw i x) (exp_pos _).le)
      (fun i _ => bounded_moment _ _ (hw i) (hm i) (hzero i) (hf i) ht)
    _ = _ := by rw [prod_const, card_univ, exp_nat_mul]

theorem simultaneous_tests (w : I → Ω → ℝ) (f : J → I → Ω → ℝ) {t T : ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (hm : ∀ i, ∑ x, w i x = 1)
    (hzero : ∀ j i, ∑ x, w i x * f j i x = 0)
    (hf : ∀ j i x, |f j i x| ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hc : (Fintype.card J : ℝ) * exp (Fintype.card I * t^2) < exp (t * T)) :
    ∃ a : I → Ω, ∀ j, ∑ i, f j i (a i) < T := by
  exact exponential_choice (productLaw w) (fun j a => ∑ i, f j i (a i)) t T _
    (fun a => prod_nonneg fun i _ => hw i (a i)) (productLaw_sum w hm) ht
    (fun j => product_moment w (f j) hw hm (hzero j) (hf j) (by rwa [abs_of_nonneg ht])) hc

#print axioms simultaneous_tests
end
end RegularityTowerHeight
