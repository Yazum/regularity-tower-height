import Papers.RegularityTowerHeight.Shores
import Mathlib.Data.Fintype.Pi

/- §78. Simultaneously cut every cell by one bit per opposite part.
Zero-mass fibres need no deletions; neither measurability nor the bit count
requires a countable generator of the ambient probability space. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores

variable {X I : Type*} [MeasurableSpace X] [Fintype I] {A : Set X}

structure Split (A : Set X) (s : I → Set X) : Prop where
  measurable : ∀ i, MeasurableSet (s i)
  disjoint : Pairwise (fun i j => Disjoint (s i) (s j))
  cover : ⋃ i, s i = A

variable {s : I → Set X}

theorem Split.mass (h : Split A s) (μ : Measure X) [IsFiniteMeasure μ] :
    ∑ i, μ.real (s i) = μ.real A :=
  (measureReal_iUnion_fintype h.disjoint h.measurable).symm.trans
    (congrArg μ.real h.cover)

theorem Split.integral (h : Split A s) {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) :
    (∑ i, ∫ x in s i, f x ∂μ) = ∫ x in A, f x ∂μ := by
  rw [← integral_iUnion_fintype h.measurable h.disjoint (fun _ => hf.integrableOn),h.cover]

omit [Fintype I] in
theorem Split.sub (h : Split A s) (i : I) : s i ⊆ A :=
  h.cover ▸ Set.subset_iUnion s i

theorem Partition.split {m : ℕ} (P : Partition X m) : Split Set.univ P.cell where
  measurable := P.measurable
  disjoint := by
    intro i j hij
    exact Set.disjoint_left.mpr fun {_} hx hy => hij ((P.cover _).unique hx hy)
  cover := Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (P.cover x).exists

def atom (A : Set X) (U : I → Set X) (w : I → Bool) :=
  {x | x ∈ A ∧ ∀ i, (x ∈ U i ↔ w i = true)}

theorem atom_split (hA : MeasurableSet A) {U : I → Set X}
    (hu : ∀ i, MeasurableSet (U i)) : Split A (atom A U) where
  measurable := by
    intro w
    have he : atom A U w = A ∩ ⋂ i, (if w i then U i else (U i)ᶜ) := by
      ext x
      simp only [atom,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter]
      refine and_congr_right fun _ => forall_congr' fun i => ?_
      cases w i <;> simp
    rw [he]
    exact hA.inter (MeasurableSet.iInter fun i => by split;exact hu i;exact (hu i).compl)
  disjoint := by
    intro w v h
    refine Set.disjoint_left.mpr fun {x} hx hy => h (funext fun i => ?_)
    have ht := (hx.2 i).symm.trans (hy.2 i)
    cases e : w i <;> cases f : v i <;> simp_all only [Bool.false_eq_true,iff_false,
      iff_true,not_true_eq_false]
  cover := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_,h⟩ => h.1,fun hx => ⟨fun i => decide (x ∈ U i),hx,fun i => by simp⟩⟩

omit [Fintype I] [MeasurableSpace X] in
theorem bit_union {U : I → Set X} (i : I) (hs : U i ⊆ A) :
    ⋃ w : {w : I → Bool // w i = true}, atom A U w.val = U i := by
  ext x
  rw [Set.mem_iUnion]
  exact ⟨fun ⟨w,h⟩ => (h.2 i).mpr w.property,fun hx =>
    ⟨⟨fun j => decide (x ∈ U j),by simp [hx]⟩,hs hx,fun _ => by simp⟩⟩

omit [Fintype I] in
theorem Split.bit {U : I → Set X} (h : Split A (atom A U)) (i : I)
    (hs : U i ⊆ A) :
    Split (U i) (fun w : {w : I → Bool // w i = true} => atom A U w.val) :=
  ⟨fun w => h.measurable w.val,fun _ _ e => h.disjoint (Subtype.val_injective.ne e),
    bit_union i hs⟩

end Shores

#print axioms Shores.Split.mass
#print axioms Shores.Split.integral
#print axioms Shores.atom_split
#print axioms Shores.Split.bit
end
end RegularityTowerHeight
