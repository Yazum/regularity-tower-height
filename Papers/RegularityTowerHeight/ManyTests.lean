import Papers.RegularityTowerHeight.Sampling
import Papers.RegularityTowerHeight.SplitLaw

/- §3.4. Independent inputs and simultaneous tests with different support sizes and different thresholds. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open Real
open scoped Classical
variable {I Ω J : Type*} [Fintype I] [Fintype Ω] [Fintype J]
    [DecidableEq I] {w : Ω → ℝ} {t : ℝ}

theorem partial_moment (h : Law w) (f : I → Ω → ℝ) (S : Finset I)
    (hf : ∀ i b, |f i b| ≤ 1) (hc : ∀ i, volume w (f i) = 0)
    (hs : ∀ i ∉ S, ∀ b, f i b = 0) (ht : |t| ≤ 1) :
    volume (productLaw (fun _ : I => w)) (fun a => exp (t * ∑ i, f i (a i))) ≤
      exp (S.card * t^2) := by
  have hzero (i : I) (hi : i ∉ S) : (∑ b, w b * exp (t * f i b)) = 1 := by
    simp only [hs i hi,mul_zero,Real.exp_zero,mul_one,h.total]
  calc
    _ = ∏ i, ∑ b, w b * exp (t*f i b) := by
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun a _ => ?_
      simp only [productLaw,mul_sum,exp_sum,prod_mul_distrib]
    _ = ∏ i ∈ S, ∑ b, w b * exp (t*f i b) :=
      (prod_subset (subset_univ S) (fun i _ hi => hzero i hi)).symm
    _ ≤ ∏ _i ∈ S, exp (t^2) := prod_le_prod
      (fun i _ => sum_nonneg fun b _ => mul_nonneg (h.pos _) (exp_pos _).le)
      (fun i _ => bounded_moment _ _ h.pos h.total (hc i) (hf i) ht)
    _ = _ := by rw [prod_const,exp_nat_mul]

def penalty (t r : ℝ) (f : I → Ω → ℝ) (a : I → Ω) := exp (t*(∑ i, f i (a i)) - t*r)

theorem penalty_bound (h : Law w) (f : I → Ω → ℝ) (S : Finset I)
    (hf : ∀ i b, |f i b| ≤ 1) (hc : ∀ i, volume w (f i) = 0)
    (hs : ∀ i ∉ S, ∀ b, f i b = 0) (ht : |t| ≤ 1) (r : ℝ) :
    volume (productLaw (fun _ : I => w)) (penalty t r f) ≤ exp (S.card*t^2 - t*r) := by
  have he := partial_moment h f S hf hc hs ht
  unfold volume penalty
  simp_rw [exp_sub,← mul_div_assoc,← sum_div]
  exact div_le_div_of_nonneg_right he (exp_pos _).le

theorem many_tests (h : Law w) (f : J → I → Ω → ℝ) (S : J → Finset I) (r : J → ℝ)
    (hf : ∀ j i b, |f j i b| ≤ 1) (hc : ∀ j i, volume w (f j i) = 0)
    (hs : ∀ j i, i ∉ S j → ∀ b, f j i b = 0) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hb : (∑ j, exp ((S j).card*t^2 - t*r j)) < 1) :
    ∃ a : I → Ω, ∀ j, (∑ i, f j i (a i)) < r j := by
  let q := productLaw (fun _ : I => w)
  have hq : Law q := ⟨fun a => prod_nonneg fun _ _ => h.pos _, productLaw_sum _ fun _ => h.total⟩
  let F := fun j => penalty t (r j) (f j)
  have he : volume q (fun a => ∑ j, F j a) < 1 := by
    rw [vol_sum q F]
    exact lt_of_le_of_lt (sum_le_sum fun j _ => penalty_bound h _ _ (hf j) (hc j) (hs j)
      (show |t| ≤ 1 by rwa [abs_of_nonneg ht]) _) hb
  by_contra! bad
  apply he.not_ge
  rw [← hq.const 1]
  refine hq.mono fun a => ?_
  obtain ⟨j,hj⟩ := bad a
  exact (Real.one_le_exp (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hj ht))).trans
    (single_le_sum (f := fun j => F j a) (fun _ _ => (exp_pos _).le) (mem_univ j))

#print axioms partial_moment
#print axioms penalty_bound
#print axioms many_tests
end
end RegularityTowerHeight
