import Papers.RegularityTowerHeight.OrdinarySquare
import Mathlib.Data.Real.Sqrt

/- v2 §4.2. Sum the square bound only within one block. The density of a region is 1/(16m). -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {I : Type*} [Fintype I] {θ α m : ℝ}

theorem square_budget (g c : I → ℝ) (h : ∀ j, α * (g j)^2 / 100 ≤ c j + 2*θ^20)
    (hc : ∑ j, c j ≤ 9/4*θ) (hm : (Fintype.card I:ℝ) = m) :
    α * (∑ j, (g j)^2) / 100 ≤ 9/4*θ + 2*m*θ^20 := by
  have he := sum_le_sum (s := univ) (fun j _ => h j)
  rw [← sum_div,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,hm] at he
  linarith only [he,hc]

theorem cauchy_budget (g : I → ℝ) (hm : (Fintype.card I:ℝ) = m) (hp : 0 < m)
    (ht : 0 < θ) (ht' : θ ≤ 1) (hsmall : m * Real.sqrt θ ≤ 1/10^20)
    (h : (1/(16*m)) * (∑ j, (g j)^2) / 100 ≤ 9/4*θ + 2*m*θ^20) :
    ∑ j, g j ≤ 80 * (m * Real.sqrt θ) := by
  have hs : θ ≤ Real.sqrt θ := by
    nlinarith [Real.sq_sqrt ht.le,Real.sqrt_nonneg θ]
  have hmθ : m * θ ≤ 1/10^20 :=
    (mul_le_mul_of_nonneg_left hs hp.le).trans hsmall
  have hξ : 2*m*θ^20 ≤ θ := by
    have ha := pow_le_pow_of_le_one ht.le ht' (show 2 ≤ 20 by decide)
    nlinarith only [mul_le_mul_of_nonneg_left ha hp.le,
      mul_le_mul_of_nonneg_right hmθ ht.le,ht]
  have hsq : (∑ j, (g j)^2) ≤ 6400*m*θ := by
    have hu : (1/(16*m)) * (∑ j, (g j)^2) / 100 ≤ 4*θ := by linarith
    field_simp at hu
    linarith only [hu]
  have hcs : (∑ j, g j)^2 ≤ m * ∑ j, (g j)^2 := by
    simpa [hm] using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) g
  apply le_of_sq_le_sq _ (by positivity)
  refine hcs.trans ((mul_le_mul_of_nonneg_left hsq hp.le).trans_eq ?_)
  rw [mul_pow,mul_pow,Real.sq_sqrt ht.le]
  ring
end V2

#print axioms V2.square_budget
#print axioms V2.cauchy_budget
end
end RegularityTowerHeight
