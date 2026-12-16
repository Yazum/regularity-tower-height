import Papers.RegularityTowerHeight.ShoreCompress

/- §1.4. Test an arbitrary universe instance of the kernel bound on finite uniform spaces. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores
open scoped unitInterval
open ProbabilityTheory (uniformOn uniformOn_univ)
universe i j
variable {n : ℕ} {p : Params} {k : ℕ}

abbrev copyIndex (z : ULift.{i} (Fin n) × I) := z.1.down

theorem copy_slice (x : Fin n) :
    {z | copyIndex.{i} z = x} =
      {z : ULift.{i} (Fin n) × I | z.1 = ULift.up x} := by
  ext ⟨⟨i⟩,t⟩
  simp [copyIndex]

theorem copy_visible [MeasurableSpace (ULift.{i} (Fin n))]
    [MeasurableSingletonClass (ULift.{i} (Fin n))] :
    Visible (copyIndex.{i} (n := n)) := by
  intro x
  rw [copy_slice]
  exact measurable_fst (measurableSet_singleton _)

theorem copy_mass [MeasurableSpace (ULift.{i} (Fin n))]
    [MeasurableSingletonClass (ULift.{i} (Fin n))] (x : Fin n) :
    lump (enlarged (uniformOn Set.univ)) copyIndex.{i} Set.univ x =
      uniform (Fin n) x := by
  have h : fibre copyIndex.{i} Set.univ x =
      fibre Prod.fst (Set.univ : Set (ULift.{i} (Fin n) × I)) (ULift.up x) := by
    ext z
    exact and_congr_right fun _ => Set.ext_iff.mp (copy_slice.{i} x) z
  have he : fibre Prod.fst (Set.univ : Set (ULift.{i} (Fin n) × I)) (ULift.up x) =
      {ULift.up x} ×ˢ (Set.univ : Set I) := by ext z; simp [fibre]
  rw [lump,h,he,measureReal_def,enlarged,Measure.prod_prod,measure_univ,mul_one,
    uniformOn_univ,Measure.count_singleton,ENNReal.toReal_div,ENNReal.toReal_one,
    ENNReal.toReal_natCast,one_div,uniform,Fintype.card_ulift]

theorem finite_tests [Nonempty (Fin n)] (h : KernelBound.{i,j} p k)
    (hu : 0 < p.u) (hv : 0 < p.v) {D : Fin n × Fin n → ℝ}
    (hw : Bounded D) : RectMixed D p.u p.v p.b p.ε k := by
  letI : MeasurableSpace (ULift.{i} (Fin n)) := ⊤
  letI : MeasurableSpace (ULift.{j} (Fin n)) := ⊤
  letI : MeasurableSingletonClass (ULift.{i} (Fin n)) := ⟨fun _ => trivial⟩
  letI : MeasurableSingletonClass (ULift.{j} (Fin n)) := ⟨fun _ => trivial⟩
  let W := fun z : ULift.{i} (Fin n) × ULift.{j} (Fin n) => D (z.1.down,z.2.down)
  obtain ⟨m,hm,l,hl,P,Q,hb⟩ := h _ _ (uniformOn Set.univ) (uniformOn Set.univ) W
    ⟨measurable_of_countable W,fun _ => hw _⟩
  exact compress copy_visible.{i} copy_visible.{j} copy_mass.{i} copy_mass.{j} hw
    hu hv hm hl (P := P) (Q := Q) hb

end Shores

#print axioms Shores.copy_mass
#print axioms Shores.finite_tests
end
end RegularityTowerHeight
