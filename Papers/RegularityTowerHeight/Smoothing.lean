import Papers.RegularityTowerHeight.Scale

/- U2. A summable majorant indexed by the two weight levels. This
separates adaptive tests from the expectation over independent shuffles. -/
namespace RegularityTowerHeight
open Finset
noncomputable section

def kernelWeight (p q : ℕ × ℕ) := decay q.1 p.1 * decay q.2 p.2
def smooth (F : ℕ × ℕ → ℝ) (p : ℕ × ℕ) := ∑' q, kernelWeight p q * F q

theorem kernel_nonneg (p q : ℕ × ℕ) : 0 ≤ kernelWeight p q :=
  mul_nonneg (decay_pos _ _).le (decay_pos _ _).le

theorem kernel_sum (m n : ℕ) (q : ℕ × ℕ) :
    ∑ p : Grid m n, kernelWeight (p.1,p.2) q ≤ 64 := by
  rw [Fintype.sum_prod_type]
  simp only [kernelWeight,← mul_sum,← sum_mul]
  exact (mul_le_mul (decay_sum_any m q.1) (decay_sum_any n q.2)
    (sum_nonneg fun _ _ => (decay_pos _ _).le) (by norm_num)).trans (by norm_num)

variable {F : ℕ × ℕ → ℝ} {B : ℝ}
    (hf : ∀ p, 0 ≤ F p) (hb : ∀ s : Finset (ℕ × ℕ), ∑ q ∈ s, F q ≤ B)

include hf in
theorem smooth_nonneg (p : ℕ × ℕ) : 0 ≤ smooth F p :=
  tsum_nonneg fun q => mul_nonneg (kernel_nonneg _ _) (hf q)

include hf hb in
theorem smooth_summable (p : ℕ × ℕ) : Summable (fun q => kernelWeight p q * F q) := by
  refine summable_of_sum_le (fun q => mul_nonneg (kernel_nonneg p q) (hf q)) (c := B) ?_
  intro s
  refine le_trans (sum_le_sum fun q _ => ?_) (hb s)
  have h (i j : ℕ) : decay i j ≤ 1 :=
    pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  exact mul_le_of_le_one_left (hf q) (mul_le_one₀ (h _ _) (decay_pos _ _).le (h _ _))

include hf hb in
theorem kernel_le_smooth (p q : ℕ × ℕ) : kernelWeight p q * F q ≤ smooth F p :=
  (smooth_summable hf hb p).le_tsum q (fun k _ => mul_nonneg (kernel_nonneg _ _) (hf k))

include hf hb in
theorem smooth_sum (m n : ℕ) : ∑ p : Grid m n, smooth F (p.1,p.2) ≤ 64 * B := by
  let A := fun p : Grid m n => fun q => kernelWeight (p.1,p.2) q * F q
  have hA : ∀ p ∈ (univ : Finset (Grid m n)), Summable (A p) :=
    fun p _ => smooth_summable hf hb _
  change (∑ p, ∑' q, A p q) ≤ _
  rw [← Summable.tsum_finsetSum hA]
  apply Real.tsum_le_of_sum_le (fun q => sum_nonneg fun p _ =>
    mul_nonneg (kernel_nonneg _ _) (hf q))
  intro s
  refine le_trans (sum_le_sum fun q _ => ?_) (le_trans (le_of_eq (mul_sum s F 64).symm)
    (mul_le_mul_of_nonneg_left (hb s) (by norm_num)))
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (kernel_sum m n q) (hf q)

#print axioms smooth_sum
end
end RegularityTowerHeight
