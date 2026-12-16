import Papers.RegularityTowerHeight.WordVariance

/- §3.2. Control the fraction of unsuccessful coordinates and both detecting sets. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {J : Type*} [Fintype J] {p ζ τ : ℝ}
    (T : WordTable J n p ζ)

def WordTable.misses (α : J → ℝ) :=
  univ.filter fun x => p*(∑ i, α i)/2 < |T.hit α x - p*(∑ i, α i)|

theorem WordTable.few_misses {α : J → ℝ} (ha : ∀ i, 0 ≤ α i ∧ α i ≤ τ)
    (ht : 0 ≤ τ) (hd : (∑ i, α i) ≤ 1) (hp : 0 < p) (hz : 0 ≤ ζ)
    {d : ℝ} (hd0 : 0 < d) (hl : d ≤ ∑ i, α i)
    (h : 800 * (p*τ + ζ*p^2) ≤ (p*d)^2) :
    200 * ((T.misses α).card:ℝ) ≤ n := by
  have hb : ((T.misses α).card:ℝ) * (p*d/2)^2 ≤ n*(p*τ+ζ*p^2) := by
    refine le_trans ?_ (T.hit_variance ha ht hd hp.le hz)
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _))
    intro x hx
    have he := (mem_filter.mp hx).2
    have h' : p*d/2 ≤ |T.hit α x - p*(∑ i, α i)| :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl hp.le) (by norm_num)).trans he.le
    exact (pow_le_pow_left₀ (by positivity) h' 2).trans_eq (sq_abs _)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (p*d)^2)
  linarith only [hb,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]

theorem WordTable.two_tests {α : J → ℝ} {a d : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1/2) (hs : 2*a ≤ p*d) (hl : d ≤ ∑ i, α i)
    {x : Fin n} (hx : x ∉ T.misses α) :
    a ≤ T.hit α x ∧ a ≤ (∑ i, α i) - T.hit α x := by
  have he : |T.hit α x - p*(∑ i, α i)| ≤ p*(∑ i, α i)/2 :=
    le_of_not_gt (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))
  rw [abs_le] at he
  have hlow := hs.trans (mul_le_mul_of_nonneg_left hl hp.le)
  have hd : 0 ≤ ∑ i, α i := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ p*∑ i, α i) hp
  have hh := mul_le_mul_of_nonneg_right hp' hd
  constructor <;> linarith

#print axioms WordTable.few_misses
#print axioms WordTable.two_tests
end
end RegularityTowerHeight
