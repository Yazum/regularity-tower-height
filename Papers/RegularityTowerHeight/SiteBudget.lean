import Papers.RegularityTowerHeight.LabelGrowth
import Papers.RegularityTowerHeight.ManyTests

/- §3.4. Separate union bounds for all line tests and all rectangle tests. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open Real
open scoped Classical

def siteCount (θ : ℝ) := ⌈1/θ^100⌉₊

structure SiteBudget (s : ℕ) (ξ : ℝ) : Prop where
  pos : 0 < s
  low : 0 < ξ
  high : ξ ≤ 1
  row : 1000*(s:ℝ)^2 < (s*(ξ/8)^2)^4
  cut : 10 < s*(ξ/8)^2

variable {s : ℕ} {θ ξ : ℝ}

theorem Small.site_lower (h : Small θ) : 1 ≤ θ^100*siteCount θ := by
  unfold siteCount
  rw [mul_comm,← div_le_iff₀ (pow_pos h.pos _)]
  exact Nat.le_ceil _

theorem Small.site_budget (h : Small θ) : SiteBudget (siteCount θ) (θ^20) := by
  have ht := h.pos
  have hs : 0 < siteCount θ := Nat.ceil_pos.mpr (div_pos one_pos (pow_pos ht _))
  have hn : 0 < (siteCount θ:ℝ) := by exact_mod_cast hs
  have hg := pow_le_pow_of_le_one ht.le h.one (by decide : 20 ≤ 60)
  have hb := pow_le_pow_left₀ ht.le h.le 20
  have hl : 10^12 * θ^60 ≤ (1:ℝ) := by linarith only [hg,hb]
  have hh : 10^12 ≤ siteCount θ * θ^40 := by
    apply le_of_mul_le_mul_right _ (pow_pos ht 60)
    linarith only [hl,h.site_lower]
  refine ⟨hs,pow_pos ht _,pow_le_one₀ ht.le h.one,?_,?_⟩
  · have hx : 10^6 * θ^20 ≤ (1:ℝ) := by linarith only [hb]
    have hy : 10^6 ≤ siteCount θ * θ^80 := by
      apply le_of_mul_le_mul_right _ (pow_pos ht 20)
      linarith only [hx,h.site_lower]
    have hz := pow_le_pow_left₀ (by norm_num) hy 2
    linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg (siteCount θ:ℝ)),pow_pos hn 2]
  · linarith only [hh]

theorem SiteBudget.two_errors (h : SiteBudget s ξ) :
    4*(s:ℝ)^2 * exp (-(s:ℝ)*(ξ/8)^2) < 1/2 ∧
    2*s*((2:ℝ)^s*(2:ℝ)^s) * exp (-((s:ℝ)^2)*(ξ/8)^2) < 1/2 := by
  have hs : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from h.pos)
  constructor
  · rw [neg_mul,exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
    have he := pow_div_factorial_le_exp ((s:ℝ)*(ξ/8)^2) (by positivity) 4
    rw [show ((Nat.factorial 4:ℕ):ℝ) = 24 by norm_num [Nat.factorial]] at he
    linarith only [he,h.row,sq_nonneg (s:ℝ)]
  · have h0 : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
    have h1 : (2:ℝ)^s ≤ exp (s:ℝ) := by
      simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) h0 s
    have h2 := h0.trans (exp_le_exp.mpr hs)
    have h3 : (s:ℝ) ≤ exp (s:ℝ) := by linarith [add_one_le_exp (s:ℝ)]
    have h4 := mul_le_mul (mul_le_mul h2 h3 (Nat.cast_nonneg _) (exp_pos _).le)
      (mul_le_mul h1 h1 (by positivity) (exp_pos _).le) (by positivity) (by positivity)
    rw [neg_mul,exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
    have ht : 2 * (2*s*((2:ℝ)^s*(2:ℝ)^s)) < exp ((s:ℝ)^2*(ξ/8)^2) := by
      refine lt_of_le_of_lt (mul_le_mul h2 h4 (by positivity) (exp_pos _).le) ?_
      simp only [← exp_add,exp_lt_exp]
      linarith only [mul_lt_mul_of_pos_left h.cut (by linarith : (0:ℝ)<s),hs]
    linarith only [ht]

#print axioms Small.site_budget
#print axioms SiteBudget.two_errors
end
end RegularityTowerHeight
