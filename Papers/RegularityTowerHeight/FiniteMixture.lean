import Papers.RegularityTowerHeight.DiscreteMeasure

/- v2 §2.4. The finite conditional version is exactly the measurable supremum over all test families. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory
variable {X Y : Type*} [Fintype X] [Fintype Y] {L : ℕ} [NeZero L] {δ : ℝ}
    {p : Fin L → X → ℝ} {q : Fin L → Y → ℝ}
    (hp : ∀ i, Law (p i)) (hq : ∀ i, Law (q i)) (D : Fin L → X × Y → ℝ)

theorem finite_response [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] (w z : Draws L) :
    responseMax (X := fun _ => X) (Y := fun _ => Y)
      (fun i => (discrete (hp i)).toMeasure) (fun i => (discrete (hq i)).toMeasure)
      D δ w z = supremumResponse p q D δ (cyclic w) (cyclic z) := by
  unfold responseMax supremumResponse
  apply congrArg sSup
  ext x
  simp only [responses,Set.mem_setOf_eq,Trial.left,Trial.right,discrete_int,
    combination,Trial.pairing,discrete_prod]
  constructor
  · rintro ⟨T,hf,hg,he⟩
    exact ⟨fun i => (T i).f,fun i => (T i).g,⟨fun i => (T i).hf.2,hf⟩,
      ⟨fun i => (T i).hg.2,hg⟩,he⟩
  rintro ⟨f,g,⟨hf,h₁⟩,⟨hg,h₂⟩,he⟩
  exact ⟨fun i => ⟨f i,g i,⟨measurable_of_finite _,hf i⟩,measurable_of_finite _,hg i⟩,
    h₁,h₂,he⟩

include hp hq in
theorem finite_mixture (hδ : 0 < δ) :
    mean₂ (uniform (Draws L)) (fun w z => (supremumResponse p q D δ (cyclic w) (cyclic z))^2) ≤
      512*δ^2/((L:ℝ)*scales L)^2 * energy p q D := by
  letI : MeasurableSpace X := ⊤
  letI : MeasurableSpace Y := ⊤
  letI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  letI : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  have he := mixture (X := fun _ => X) (Y := fun _ => Y)
    (fun i => (discrete (hp i)).toMeasure) (fun i => (discrete (hq i)).toMeasure)
    D (fun i => discrete_L2 _ _) hδ
  simp_rw [finite_response,discrete_square] at he
  exact he
end V2

#print axioms V2.finite_response
#print axioms V2.finite_mixture
end
end RegularityTowerHeight
