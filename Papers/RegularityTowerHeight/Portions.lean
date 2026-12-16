import Papers.RegularityTowerHeight.Atomless

/- v2 §5.1. Allocate the prescribed real masses even on a null set, with exact pointwise coverage. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X I : Type*} [MeasurableSpace X] [Fintype I] {μ : Measure X} [IsFiniteMeasure μ]
    {A : Set X} {w : I → ℝ}

omit [Fintype I] in
theorem portions (h : Divisible μ) (hA : MeasurableSet A) (hw : ∀ i, 0 ≤ w i)
    (s : Finset I) (hs : s.Nonempty) (hm : ∑ i ∈ s, w i = μ.real A) :
    ∃ U : I → Set X, (∀ i ∈ s, U i ⊆ A ∧ MeasurableSet (U i) ∧ μ.real (U i) = w i) ∧
      (∀ x ∈ A, ∃! i, i ∈ s ∧ x ∈ U i) := by
  induction s using Finset.induction_on generalizing A with
  | empty => simp at hs
  | @insert a s ha ih =>
    rw [sum_insert ha] at hm
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [sum_empty,add_zero] at hm
      exact ⟨fun _ => A,fun i hi => ⟨Set.Subset.rfl,hA,
        by rw [show i = a by simpa using hi,hm]⟩,
        fun x hx => ⟨a,⟨by simp,hx⟩,fun i hi => by simpa using hi.1⟩⟩
    obtain ⟨S,hs',hS,he⟩ := h A hA (w a) (hw a)
      ((le_add_of_nonneg_right (sum_nonneg fun i _ => hw i)).trans_eq hm)
    obtain ⟨U,hu,hc⟩ := ih (hA.diff hS) hne (by rw [measureReal_diff hs' hS,he];linarith)
    let V := fun i => if i = a then S else U i
    have hy i (hi : i ∈ s) : V i = U i := if_neg (ne_of_mem_of_not_mem hi ha)
    refine ⟨V,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simp only [V,ite_true];exact ⟨hs',hS,he⟩
      rw [hy i hi]
      exact ⟨(hu i hi).1.trans Set.diff_subset,(hu i hi).2⟩
    intro x hx
    by_cases hxs : x ∈ S
    · refine ⟨a,⟨mem_insert_self _ _,by simpa [V] using hxs⟩,?_⟩
      rintro i ⟨hi,hxi⟩
      rcases mem_insert.mp hi with rfl|hi
      · rfl
      rw [hy i hi] at hxi
      exact (((hu i hi).1 hxi).2 hxs).elim
    obtain ⟨i,⟨hi,hxi⟩,huniq⟩ := hc x ⟨hx,hxs⟩
    refine ⟨i,⟨mem_insert_of_mem hi,by rw [hy i hi];exact hxi⟩,?_⟩
    rintro j ⟨hj,hxj⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact (hxs (by simpa [V] using hxj)).elim
    rw [hy j hj] at hxj
    exact huniq j ⟨hj,hxj⟩

theorem split_exact [Nonempty I] (h : Divisible μ) (hA : MeasurableSet A)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = μ.real A) :
    ∃ U : I → Set X, Split A U ∧ ∀ i, μ.real (U i) = w i := by
  obtain ⟨U,hu,hc⟩ := portions h hA hw univ univ_nonempty hm
  simp only [mem_univ,true_and,forall_const] at hu hc
  refine ⟨U,⟨fun i => (hu i).2.1,?_,?_⟩,fun i => (hu i).2.2⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun {x} hi hj => hij ((hc x ((hu i).1 hi)).unique hi hj)
  ext x
  exact ⟨fun hx => by obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx; exact (hu i).1 hi,
    fun hx => Set.mem_iUnion.mpr (hc x hx).exists⟩
end Measured
end V2

#print axioms V2.Measured.portions
#print axioms V2.Measured.split_exact
end
end RegularityTowerHeight
