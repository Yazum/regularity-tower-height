import Papers.RegularityTowerHeight.Quantile

/- §§1.4, 2.1. Splitting only the score level that contains the desired
quantile. A single uniform auxiliary coordinate suffices on any probability space. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores

open scoped unitInterval
variable {X : Type*} [MeasurableSpace X]

def Divisible (μ : Measure X) :=
  ∀ (A : Set X), MeasurableSet A → ∀ r : ℝ, 0 ≤ r → r ≤ μ.real A →
    ∃ S ⊆ A, MeasurableSet S ∧ μ.real S = r

theorem aux_divisible (μ : Measure X) [IsProbabilityMeasure μ] : Divisible (enlarged μ) := by
  letI : IsProbabilityMeasure (enlarged μ) := by unfold enlarged; infer_instance
  intro A ha r hr ht
  let f := fun z : X × I => (z.2:ℝ)
  have hf : Measurable f := measurable_subtype_coe.comp measurable_snd
  have hb (z : X × I) : |f z| ≤ 1 := by
    unfold f
    rw [abs_of_nonneg z.2.property.1]
    exact z.2.property.2
  obtain ⟨t,h1,h2⟩ := quantile ha hf zero_le_one hb hr ht
  let L := {x : I | (x:ℝ) = t}
  have hL : L.Subsingleton := fun _ hx _ hy => Subtype.ext (hx.trans hy.symm)
  let B := (Set.univ : Set X) ×ˢ L
  have hz : (enlarged μ).real B = 0 := by
    rw [measureReal_def,enlarged,Measure.prod_prod,hL.measure_zero,mul_zero,ENNReal.toReal_zero]
  refine ⟨above A f t,fun _ hx => hx.1,ha.inter (measurableSet_lt measurable_const hf),
    le_antisymm h1 ?_⟩
  have hh : {x | x ∈ A ∧ t ≤ f x} ⊆ above A f t ∪ B := by
    intro z hz'
    rcases hz'.2.eq_or_lt with he | he
    · exact Or.inr ⟨Set.mem_univ _,he.symm⟩
    · exact Or.inl ⟨hz'.1,he⟩
  exact h2.trans ((measureReal_mono hh).trans
    ((measureReal_union_le _ _).trans_eq (by rw [hz,add_zero])))

variable {μ : Measure X} [IsFiniteMeasure μ]

theorem top_slice (hμ : Divisible μ) {A : Set X} (hA : MeasurableSet A)
    {f : X → ℝ} (hf : Measurable f) {c r : ℝ} (hc : 0 ≤ c) (hb : ∀ x, |f x| ≤ c)
    (hr : 0 ≤ r) (ht : r ≤ μ.real A) :
    ∃ (t : ℝ) (S : Set X), MeasurableSet S ∧ μ.real S = r ∧
      above A f t ⊆ S ∧ S ⊆ {x | x ∈ A ∧ t ≤ f x} := by
  obtain ⟨t,h1,h2⟩ := quantile hA hf hc hb hr ht
  let U := {x | x ∈ A ∧ t ≤ f x}
  let V := above A f t
  have hu : MeasurableSet U := hA.inter (measurableSet_le measurable_const hf)
  have hv : MeasurableSet V := hA.inter (measurableSet_lt measurable_const hf)
  have hsub : V ⊆ U := fun _ hx => ⟨hx.1,hx.2.le⟩
  obtain ⟨S,hs,hm,he⟩ := hμ (U \ V) (hu.diff hv) (r-μ.real V) (sub_nonneg.mpr h1)
    (by rw [measureReal_diff hsub hv];exact sub_le_sub h2 le_rfl)
  have hd : Disjoint V S := Set.disjoint_left.mpr fun {_} hx hy => (hs hy).2 hx
  refine ⟨t,V ∪ S,hv.union hm,?_,Set.subset_union_left,Set.union_subset hsub
    (fun _ h => (hs h).1)⟩
  rw [measureReal_union hd hm,he]
  ring

end Shores

#print axioms Shores.aux_divisible
#print axioms Shores.top_slice
end
end RegularityTowerHeight
