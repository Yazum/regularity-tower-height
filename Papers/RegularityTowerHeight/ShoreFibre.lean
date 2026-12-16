import Papers.RegularityTowerHeight.ShoreWeightedUpper
import Papers.RegularityTowerHeight.ShoreRounding

/- §5.1. A finite observation of an arbitrary partition on a probability space. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores
variable {Z X : Type*} [MeasurableSpace Z] [Fintype X]
    {μ : Measure Z} [IsProbabilityMeasure μ] {A : Set Z}
    {π : Z → X}

def fibre (π : Z → X) (A : Set Z) (x : X) := {z | z ∈ A ∧ π z = x}
def lump (μ : Measure Z) (π : Z → X) (A : Set Z) (x : X) := μ.real (fibre π A x)
def Visible (π : Z → X) := ∀ x, MeasurableSet {z | π z = x}

omit [Fintype X] in
theorem Visible.split (hπ : Visible π) (hA : MeasurableSet A) : Split A (fibre π A) where
  measurable := fun x => hA.inter (hπ x)
  disjoint := fun _ _ hn => Set.disjoint_left.mpr fun {_} hz hw => hn (hz.2.symm.trans hw.2)
  cover := by
    ext z
    exact ⟨fun h => (Set.mem_iUnion.mp h).choose_spec.1,
      fun hz => Set.mem_iUnion.mpr ⟨π z,hz,rfl⟩⟩

omit [Fintype X] in
theorem fibre_total (h : Visible π) {m : ℕ} (P : Partition Z m) (x : X) :
    ∑ i, lump μ π (P.cell i) x = lump μ π Set.univ x := by
  have hπ' : ∀ hπ : Visible π, Split (fibre π Set.univ x) (fun i => fibre π (P.cell i) x) := by
    intro hπ
    refine ⟨fun i => (P.measurable i).inter (hπ x),?_,?_⟩
    · intro i j hij
      exact Set.disjoint_left.mpr fun {_} ha hb =>
        hij ((P.cover _).unique ha.1 hb.1)
    · ext z
      rw [Set.mem_iUnion]
      exact ⟨fun ⟨_,_,he⟩ => ⟨Set.mem_univ _,he⟩,fun hz =>
        ⟨(P.cover z).exists.choose,(P.cover z).exists.choose_spec,hz.2⟩⟩
  exact (hπ' h).mass μ

omit [IsProbabilityMeasure μ] in
theorem Visible.eval (hπ : Visible π) (hA : MeasurableSet A)
    (f : X → ℝ) (hi : Integrable (fun z => f (π z)) μ) :
    (∫ z in A, f (π z) ∂μ) = ∑ x, lump μ π A x * f x := by
  rw [← (hπ.split hA).integral hi]
  refine sum_congr rfl fun x _ => ?_
  rw [setIntegral_congr_fun ((hπ.split hA).measurable x)
    (g := fun _ => f x) (fun _ hz => congrArg f hz.2),setIntegral_const,smul_eq_mul]
  rfl

omit [Fintype X] in
theorem Visible.pair {Y U : Type*} [MeasurableSpace U] {σ : U → Y}
    (hπ : Visible π) (hσ : Visible σ) : Visible (fun z : Z × U => (π z.1,σ z.2)) := by
  intro w
  convert (hπ w.1).prod (hσ w.2) using 1
  ext z
  simp [Prod.ext_iff]

omit [Fintype X] [IsProbabilityMeasure μ] in
theorem lump_pair {Y U : Type*} [MeasurableSpace U] (ν : Measure U) [SFinite ν] (σ : U → Y)
    (B : Set U) (w : X × Y) :
    lump (μ.prod ν) (fun z => (π z.1,σ z.2)) (A ×ˢ B) w =
      lump μ π A w.1 * lump ν σ B w.2 := by
  have he : fibre (fun z : Z × U => (π z.1,σ z.2)) (A ×ˢ B) w =
      fibre π A w.1 ×ˢ fibre σ B w.2 := by
    ext z
    simp only [fibre,Set.mem_setOf_eq,Set.mem_prod,Prod.ext_iff]
    tauto
  rw [lump,he,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  rfl

end Shores

#print axioms Shores.fibre_total
#print axioms Shores.Visible.eval
#print axioms Shores.lump_pair
end
end RegularityTowerHeight
