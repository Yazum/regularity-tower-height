import Papers.RegularityTowerHeight.Portions
import Papers.RegularityTowerHeight.ShoreTicket

/- v2 §5.1. Prescribe the joint distribution of a finite observation and a new label. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X I J : Type*} [MeasurableSpace X] [Fintype I] [Fintype J]
    {μ : Measure X} [IsProbabilityMeasure μ] {π : X → I} {w : J → I → ℝ}

omit [Fintype I] [Fintype J] in
theorem tag {U : J → Set X} (h : Split Set.univ U) :
    ∃ f : X → J, Visible f ∧ ∀ j, {x | f x = j} = U j := by
  have hx (x : X) : ∃ j, x ∈ U j :=
    Set.mem_iUnion.mp (by rw [h.cover];exact Set.mem_univ _)
  choose f hf using hx
  have he (j : J) : {x | f x = j} = U j := by
    ext x
    change f x = j ↔ x ∈ U j
    exact ⟨fun hj => hj ▸ hf x,fun hu => by
      by_contra hn
      exact Set.disjoint_left.mp (h.disjoint hn) (hf x) hu⟩
  exact ⟨f,fun j => by rw [he];exact h.measurable _,he⟩

theorem paint [Nonempty J] (h : Divisible μ) (hπ : Visible π)
    (hw : ∀ j i, 0 ≤ w j i) (he : ∀ i, ∑ j, w j i = lump μ π Set.univ i) :
    ∃ f : X → J, Visible f ∧ ∀ j, lump μ π {x | f x = j} = w j := by
  have hp := hπ.split MeasurableSet.univ
  choose U hu hm using fun i => split_exact h (hp.measurable i)
    (w := fun j => w j i) (fun j => hw j i) (he i)
  let V := fun j => ⋃ i, U i j
  have hh (i j) {x : X} (hx : x ∈ U i j) : π x = i := ((hu i).sub j hx).2
  have hv : Split Set.univ V := by
    refine ⟨fun j => MeasurableSet.iUnion fun i => (hu i).measurable j,?_,?_⟩
    · intro j k hne
      apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hy
      have hli := (hh l k hl).symm.trans (hh i j hi)
      subst l
      exact Set.disjoint_left.mp ((hu i).disjoint hne) hi hl
    · unfold V
      rw [Set.iUnion_comm]
      simp_rw [fun i => (hu i).cover]
      exact hp.cover
  obtain ⟨f,hf,hf'⟩ := tag hv
  refine ⟨f,hf,fun j => ?_⟩
  funext i
  have heq : fibre π (V j) i = U i j := by
    ext x
    constructor
    · rintro ⟨hx,hi⟩
      obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hx
      exact ((hh l j hl).symm.trans hi) ▸ hl
    exact fun hx => ⟨Set.mem_iUnion.mpr ⟨i,hx⟩,hh i j hx⟩
  rw [hf',lump,heq,hm]

theorem label_size (hπ : Visible π) (A : Set X) (ha : MeasurableSet A) :
    ∑ i, lump μ π A i = μ.real A := (hπ.split ha).mass μ
end Measured
end V2

#print axioms V2.Measured.tag
#print axioms V2.Measured.paint
#print axioms V2.Measured.label_size
end
end RegularityTowerHeight
