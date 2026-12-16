import Papers.RegularityTowerHeight.Subcoupling

/- v2 §3.3. Decompose into normalized partial permutation matrices using the completed matrix. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Matrix
variable {X : Type*} [Fintype X] [DecidableEq X]

def partialLaw (f : X → Option X) (z : X × X) :=
  (Fintype.card X:ℝ)⁻¹ * flag (f z.1 = some z.2)

abbrev Matchings (X : Type*) [Fintype X] :=
  {f : X → Option X // Subcoupling (partialLaw f)}

theorem matching_count :
    Fintype.card (Matchings X) ≤ (Fintype.card X+1) ^ Fintype.card X := by
  simpa [Fintype.card_fun] using
    (Fintype.card_le_of_injective (Subtype.val : Matchings X → X → Option X)
      Subtype.val_injective)

def restrictPerm (σ : Equiv.Perm (X ⊕ X)) (i : X) : Option X :=
  Sum.elim some (fun _ => none) (σ (.inl i))

theorem partial_entry (σ : Equiv.Perm (X ⊕ X)) (i j : X) :
    partialLaw (restrictPerm σ) (i,j) =
      (Fintype.card X:ℝ)⁻¹ * σ.permMatrix ℝ (.inl i) (.inl j) := by
  simp only [partialLaw,restrictPerm,flag,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,
    Option.mem_def,Option.some.injEq]
  have hh (y : X ⊕ X) :
      Sum.elim some (fun _ => none) y = some j ↔ y = Sum.inl j := by
    cases y <;> simp
  simp only [hh]

theorem partial_valid (σ : Equiv.Perm (X ⊕ X)) :
    Subcoupling (partialLaw (restrictPerm σ)) := by
  have h : σ.permMatrix ℝ ∈ doublyStochastic ℝ (X ⊕ X) :=
    permMatrix_mem_doublyStochastic
  constructor
  · rintro ⟨i,j⟩
    rw [partial_entry]
    exact mul_nonneg (by positivity) (h.1 _ _)
  · intro i
    simp only [partial_entry,← mul_sum]
    apply mul_le_of_le_one_right (by positivity)
    have ht := sum_row_of_mem_doublyStochastic h (.inl i)
    rw [Fintype.sum_sum_type] at ht
    exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => h.1 _ _)).trans_eq ht
  intro j
  simp only [partial_entry,← mul_sum]
  apply mul_le_of_le_one_right (by positivity)
  have ht := sum_col_of_mem_doublyStochastic h (.inl j)
  rw [Fintype.sum_sum_type] at ht
  exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => h.1 _ _)).trans_eq ht

theorem Subcoupling.decompose [Nonempty X] {w : X × X → ℝ} (h : Subcoupling w) :
    ∃ p : Equiv.Perm (X ⊕ X) → ℝ, Law p ∧ ∀ z,
      volume p (fun σ => partialLaw (restrictPerm σ) z) = w z := by
  obtain ⟨M,hM,hc⟩ := h.complete
  obtain ⟨p,hp,hs,hm⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  refine ⟨p,⟨hp,hs⟩,?_⟩
  rintro ⟨i,j⟩
  have hq := congrArg (fun A : Matrix (X ⊕ X) (X ⊕ X) ℝ => A (.inl i) (.inl j)) hm
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hc] at hq
  simp only [partial_entry,volume]
  simp_rw [mul_left_comm (p _) ((Fintype.card X:ℝ)⁻¹),← mul_sum,hq]
  exact inv_mul_cancel_left₀ (by positivity) _
end V2

#print axioms V2.matching_count
#print axioms V2.partial_valid
#print axioms V2.Subcoupling.decompose
end
end RegularityTowerHeight
