import Papers.RegularityTowerHeight.ShoreFibre

/- §5.1. Conditional finite laws on observed labels, with arbitrary defaults on null labels. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores
variable {Z X : Type*} [MeasurableSpace Z] [Fintype X]
    {μ : Measure Z} [IsProbabilityMeasure μ] {A : Set Z} {π : Z → X}

theorem Visible.test (hπ : Visible π) {f : X → ℝ} (hf : Bounded f) :
    Test (fun z => f (π z)) := by
  refine ⟨?_,fun _ => hf _⟩
  intro S _
  have h : (fun z => f (π z)) ⁻¹' S = ⋃ i : {i // f i ∈ S}, {z | π z = i.val} := by
    ext z
    exact ⟨fun hz => Set.mem_iUnion.mpr ⟨⟨π z,hz⟩,rfl⟩,fun hz => by
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      change f (π z) ∈ S
      rw [show π z = i.val from hi]
      exact i.property⟩
  rw [h]
  exact MeasurableSet.iUnion fun i => hπ i

def ticket (μ : Measure Z) (π : Z → X) (A : Set Z) (x : X) :=
  if μ.real A = 0 then uniform X x else lump μ π A x / μ.real A

theorem ticket_joint (μ : Measure Z) [IsProbabilityMeasure μ] (π : Z → X)
    (A : Set Z) (x : X) :
    μ.real A * ticket μ π A x = lump μ π A x := by
  unfold ticket
  split
  next h =>
    rw [h,zero_mul]
    exact le_antisymm measureReal_nonneg
      ((measureReal_mono (show fibre π A x ⊆ A from fun _ hz => hz.1)).trans_eq h)
  next h => exact mul_div_cancel₀ _ h

theorem ticket_law [Nonempty X] (hπ : Visible π) (hA : MeasurableSet A) :
    Law (ticket μ π A) := by
  by_cases h : μ.real A = 0
  · rw [show ticket μ π A = uniform X by funext x;rw [ticket,if_pos h]]
    exact unifLaw X
  refine ⟨fun x => ?_,?_⟩
  · rw [ticket,if_neg h]
    exact div_nonneg measureReal_nonneg measureReal_nonneg
  simp only [ticket,if_neg h,← sum_div,lump,(hπ.split hA).mass,div_self h]

theorem ticket_mixture [Nonempty X] (hπ : Visible π)
    (ht : ∀ x, lump μ π Set.univ x = uniform X x) {m : ℕ} (P : Partition Z m) :
    Mixture (fun i => μ.real (P.cell i)) (fun i => ticket μ π (P.cell i)) := by
  refine ⟨⟨fun _ => measureReal_nonneg,?_⟩,fun i => ticket_law hπ (P.measurable i),?_⟩
  · rw [P.split.mass,probReal_univ]
  intro x
  simp only [RegularityTowerHeight.volume,ticket_joint,fibre_total hπ P,ht]

theorem ticket_test (hπ : Visible π) (hA : MeasurableSet A) {x : X → ℝ} {u : ℝ}
    (hx : Submass (ticket μ π A) u x) :
    ∃ f : X → ℝ, Test (fun z => f (π z)) ∧
      (∀ i, lump μ π A i * f i = μ.real A * x i) ∧
      (∫ z in A, f (π z) ∂μ) = μ.real A * ∑ i, x i := by
  obtain ⟨f,hf,ht⟩ := sub_test hx.1
  have hj (i : X) : lump μ π A i * f i = μ.real A * x i := by
    rw [← ticket_joint,mul_assoc,ht]
  refine ⟨f,hπ.test hf,hj,?_⟩
  rw [hπ.eval hA f ((hπ.test hf).int μ),mul_sum]
  exact sum_congr rfl fun i _ => hj i

end Shores

#print axioms Shores.ticket_joint
#print axioms Shores.ticket_mixture
#print axioms Shores.ticket_test
end
end RegularityTowerHeight
