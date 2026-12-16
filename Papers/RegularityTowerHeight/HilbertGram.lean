import Papers.RegularityTowerHeight.Gram
import Mathlib.MeasureTheory.Function.L2Space

/- v2 (2.3). A bounded absolute Gram row sum controls signed inner products in a real Hilbert space. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset I) (v : I → E)

theorem gram_synthesis (hr : ∀ i ∈ s, ∑ j ∈ s, |inner ℝ (v i) (v j)| ≤ 256) (c : I → ℝ) :
    let z := ∑ i ∈ s, c i • v i
    inner ℝ z z ≤ 256 * ∑ i ∈ s, c i ^ 2 := by
  let H := fun i j => c i ^ 2 * |inner ℝ (v i) (v j)|
  have hrow : (∑ i ∈ s, ∑ j ∈ s, H i j) ≤ 256 * ∑ i ∈ s, c i ^ 2 := by
    rw [mul_comm, sum_mul]
    refine sum_le_sum fun i hi => ?_
    unfold H
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hr i hi) (sq_nonneg _)
  have hp (i j : I) : 2 * (c i * (c j * inner ℝ (v i) (v j))) ≤ H i j + H j i := by
    unfold H
    rw [real_inner_comm (v i) (v j)]
    rcases le_total 0 (inner ℝ (v i) (v j)) with h | h
    · rw [abs_of_nonneg h]
      linarith only [mul_nonneg (sq_nonneg (c i - c j)) h]
    · rw [abs_of_nonpos h]
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (c i + c j)) h]
  let z := ∑ i ∈ s, c i • v i
  have hsum : 2 * inner ℝ z z ≤ ∑ i ∈ s, ∑ j ∈ s, (H i j + H j i) := by
    unfold z
    rw [sum_inner]
    simp only [real_inner_smul_left,inner_sum,real_inner_smul_right,mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => by rw [mul_left_comm (c j) (c i)];exact hp i j
  have hswap : (∑ i ∈ s, ∑ j ∈ s, H j i) = ∑ i ∈ s, ∑ j ∈ s, H i j := sum_comm
  simp only [sum_add_distrib] at hsum
  change inner ℝ z z ≤ _
  linarith only [hrow,hsum,hswap]

theorem gram_l2 (hr : ∀ i ∈ s, ∑ j ∈ s, |inner ℝ (v i) (v j)| ≤ 256) (D : E) :
    ∑ i ∈ s, (inner ℝ D (v i))^2 ≤ 256 * inner ℝ D D := by
  let c := fun i => inner ℝ D (v i)
  let z := ∑ i ∈ s, c i • v i
  have he : inner ℝ D z = ∑ i ∈ s, c i ^ 2 := by
    unfold z
    rw [inner_sum]
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_right,sq]
  have h : 0 ≤ inner ℝ ((256:ℝ) • D-z) ((256:ℝ) • D-z) := real_inner_self_nonneg
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm D z,he] at h
  have hb : inner ℝ z z ≤ 256 * ∑ i ∈ s, c i ^ 2 := gram_synthesis s v hr c
  change ∑ i ∈ s, c i^2 ≤ _
  linarith only [hb,h]
end V2

#print axioms V2.gram_synthesis
#print axioms V2.gram_l2
end
end RegularityTowerHeight
