import Mathlib.Analysis.Convex.Birkhoff
import Papers.RegularityTowerHeight.FiniteEvents

/- v2 §3.3. Complete a substochastic matrix by diagonal slacks and a transposed copy. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Matrix
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The two marginals can have unequal point masses, but both are dominated
by counting probability. The missing mass may be one. -/
structure Subcoupling (w : X × X → ℝ) : Prop where
  pos : ∀ z, 0 ≤ w z
  row : ∀ i, ∑ j, w (i,j) ≤ (Fintype.card X:ℝ)⁻¹
  col : ∀ j, ∑ i, w (i,j) ≤ (Fintype.card X:ℝ)⁻¹

def doubled (M : Matrix X X ℝ) : Matrix (X ⊕ X) (X ⊕ X) ℝ :=
  Matrix.of (Sum.elim
    (fun i => Sum.elim (fun j => M i j)
      (fun j => if i = j then 1 - ∑ k, M i k else 0))
    (fun i => Sum.elim (fun j => if i = j then 1 - ∑ k, M k j else 0)
      (fun j => M j i)))

theorem doubled_mem (M : Matrix X X ℝ) (hp : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j ≤ 1) (hc : ∀ j, ∑ i, M i j ≤ 1) :
    doubled M ∈ doublyStochastic ℝ (X ⊕ X) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_,?_,?_⟩
  · rintro (i|i) (j|j) <;> simp only [doubled,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]
    · exact hp _ _
    · split
      · exact sub_nonneg.mpr (hr _)
      exact le_rfl
    · split
      · exact sub_nonneg.mpr (hc _)
      exact le_rfl
    exact hp _ _
  · rintro (i|i) <;> simp [doubled,Fintype.sum_sum_type]
  · rintro (j|j) <;> simp [doubled,Fintype.sum_sum_type]

theorem Subcoupling.complete [Nonempty X] {w : X × X → ℝ} (h : Subcoupling w) :
    ∃ M ∈ doublyStochastic ℝ (X ⊕ X), ∀ i j,
      M (.inl i) (.inl j) = Fintype.card X * w (i,j) := by
  let M := Matrix.of fun i j => (Fintype.card X:ℝ) * w (i,j)
  refine ⟨doubled M,doubled_mem M (fun i j => mul_nonneg (Nat.cast_nonneg _) (h.pos _))
    ?_ ?_,fun _ _ => rfl⟩
  · intro i
    simp only [M,Matrix.of_apply,← mul_sum]
    exact (mul_le_mul_of_nonneg_left (h.row i) (Nat.cast_nonneg _)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  · intro j
    simp only [M,Matrix.of_apply,← mul_sum]
    exact (mul_le_mul_of_nonneg_left (h.col j) (Nat.cast_nonneg _)).trans_eq
      (mul_inv_cancel₀ (by positivity))
end V2

#print axioms V2.doubled_mem
#print axioms V2.Subcoupling.complete
end
end RegularityTowerHeight
