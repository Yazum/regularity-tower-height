import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- U1. The finite Gram estimate for arbitrary nonnegative weights.
Neither the weights nor the test vectors have to be strictly positive. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {Ω I : Type*} [Fintype Ω] [Fintype I]

def dot (w f g : Ω → ℝ) : ℝ := ∑ x, w x * (f x * g x)

theorem dot_comm (w f g : Ω → ℝ) : dot w f g = dot w g f :=
  sum_congr rfl fun _ _ => by ring

theorem dot_self_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (f : Ω → ℝ) :
    0 ≤ dot w f f :=
  sum_nonneg fun x _ => mul_nonneg (hw x) (mul_self_nonneg _)

theorem dot_cauchy {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (f g : Ω → ℝ) :
    dot w f g ^ 2 ≤ dot w f f * dot w g g := by
  unfold dot
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => mul_nonneg (hw i) (mul_self_nonneg _))
    (fun i _ => mul_nonneg (hw i) (mul_self_nonneg _))
    (fun i _ => le_of_eq (by ring))

def synth (v : I → Ω → ℝ) (c : I → ℝ) (x : Ω) := ∑ i, c i * v i x

theorem dot_synth (w f : Ω → ℝ) (v : I → Ω → ℝ) (c : I → ℝ) :
    dot w f (synth v c) = ∑ i, c i * dot w f (v i) := by
  unfold dot synth
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring

theorem gram_row (w : Ω → ℝ) (v : I → Ω → ℝ) (c : I → ℝ) {B : ℝ}
    (hr : ∀ i, ∑ j, |dot w (v i) (v j)| ≤ B) :
    dot w (synth v c) (synth v c) ≤ B * ∑ i, c i ^ 2 := by
  let H := fun i j => c i ^ 2 * |dot w (v i) (v j)|
  have hrow : (∑ i, ∑ j, H i j) ≤ B * ∑ i, c i ^ 2 := by
    rw [mul_comm, sum_mul]
    refine sum_le_sum fun i _ => ?_
    unfold H
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)
  have hp (i j : I) : 2 * (c i * (c j * dot w (v i) (v j))) ≤ H i j + H j i := by
    unfold H
    rw [dot_comm w (v j) (v i)]
    rcases le_total 0 (dot w (v i) (v j)) with h | h
    · rw [abs_of_nonneg h]
      linarith only [mul_nonneg (sq_nonneg (c i - c j)) h]
    · rw [abs_of_nonpos h]
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (c i + c j)) h]
  have hsum : 2 * dot w (synth v c) (synth v c) ≤
      ∑ i, ∑ j, (H i j + H j i) := by
    rw [dot_synth]
    simp_rw [show ∀ i, dot w (synth v c) (v i) = ∑ j, c j * dot w (v i) (v j)
      from fun i => (dot_comm _ _ _).trans (dot_synth _ _ _ _), mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => hp i j
  have hswap : (∑ i, ∑ j, H j i) = ∑ i, ∑ j, H i j := sum_comm
  simp only [sum_add_distrib] at hsum
  linarith only [hrow,hsum,hswap]

theorem gram_analysis {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (v : I → Ω → ℝ)
    (f : Ω → ℝ) {B : ℝ} (hB : 0 ≤ B) (hr : ∀ i, ∑ j, |dot w (v i) (v j)| ≤ B) :
    ∑ i, dot w f (v i) ^ 2 ≤ B * dot w f f := by
  let c : I → ℝ := fun i => dot w f (v i)
  have hc : dot w f (synth v c) = ∑ i, c i ^ 2 := by
    rw [dot_synth]
    exact sum_congr rfl fun i _ => (sq (c i)).symm
  have hnonneg := dot_self_nonneg hw f
  have h := (dot_cauchy hw f (synth v c)).trans
    (mul_le_mul_of_nonneg_left (gram_row w v c hr) hnonneg)
  rw [hc,sq] at h
  change ∑ i, c i ^ 2 ≤ B * dot w f f
  rcases (sum_nonneg (s := univ) (fun i _ => sq_nonneg (c i))).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg hB hnonneg
  · apply le_of_mul_le_mul_right _ hz
    linarith only [h]

#print axioms gram_analysis
end
end RegularityTowerHeight
