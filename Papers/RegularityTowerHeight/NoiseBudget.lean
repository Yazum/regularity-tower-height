import Papers.RegularityTowerHeight.DetectionBounds

/- v2 (3.13). Count ordered cross terms separately from the square terms. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Real
variable {I : Type*} (J : Finset I) {a r : ℝ}

theorem split_squares (F : I → I → ℝ) (hr : 0 ≤ r)
    (hdiag : ∀ i ∈ J, F i i ≤ a)
    (hcross : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → |F i j| ≤ r) :
    (∑ i ∈ J, ∑ j ∈ J, F i j) ≤ J.card*a + (J.card:ℝ)^2*r := by
  have hu (i) (hi : i ∈ J) : (∑ j ∈ J, F i j) ≤ a + J.card*r := by
    calc
      _ ≤ ∑ j ∈ J, ((if i = j then a else 0) + r) := by
        refine sum_le_sum fun j hj => ?_
        by_cases h : i = j
        · subst j
          rw [if_pos rfl]
          exact (hdiag i hi).trans (le_add_of_nonneg_right hr)
        rw [if_neg h,zero_add]
        exact (abs_le.mp (hcross i hi j hj h)).2
      _ = _ := by simp [sum_add_distrib,hi]
  refine (sum_le_sum hu).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

theorem noise_budget {θ n γ w M : ℝ} (h : Small θ) (hm : 0 ≤ M)
    (hg : γ^2 ≤ 1) (hn : 0 ≤ n) (hn' : n*θ^5 ≤ 1) (hv : γ^2*n*w ≤ 1/10^6) :
    γ^2 * (n*(w*M + θ^80) + n^2*(1/sqrt (siteCount θ))) ≤ M/10^6 + θ^30 := by
  have ht := h.pos
  have h₁ : n * θ^80 ≤ θ^75 := by
    linarith only [mul_le_mul_of_nonneg_right hn' (pow_nonneg ht.le 75)]
  have h₂ : n^2*(1/sqrt (siteCount θ)) ≤ θ^40 := by
    refine (mul_le_mul_of_nonneg_left (post_error h) (sq_nonneg n)).trans ?_
    have hu := pow_le_pow_left₀ (mul_nonneg hn (pow_nonneg ht.le _)) hn' 2
    linarith only [mul_le_mul_of_nonneg_right hu (pow_nonneg ht.le 40)]
  have h₃ : n*θ^80 + n^2*(1/sqrt (siteCount θ)) ≤ θ^30 := by
    linarith only [h₁,h₂,pow_le_pow_of_le_one ht.le h.one (by decide : 31 ≤ 75),
      pow_le_pow_of_le_one ht.le h.one (by decide : 31 ≤ 40),
      mul_le_mul_of_nonneg_right h.le (pow_nonneg ht.le 30),pow_nonneg ht.le 30]
  linarith only [mul_le_mul_of_nonneg_right hv hm,
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg γ),
    mul_le_of_le_one_left (pow_nonneg ht.le 30) hg]
end V2

#print axioms V2.split_squares
#print axioms V2.noise_budget
end
end RegularityTowerHeight
