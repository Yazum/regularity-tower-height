import Papers.RegularityTowerHeight.PaperShores

/- v2 §1.4. The fractional condition gives all measurable indicator tests, including diagonal pairs. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
open scoped unitInterval
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W V : X × Y → ℝ} {ξ : ℝ}

theorem indicator_test {A S : Set X} (hS : MeasurableSet S) (hs : S ⊆ A)
    (μ : Measure X) :
    Test (S.indicator (fun _ => (1:ℝ))) ∧
      (∫ x in A, S.indicator (fun _ => (1:ℝ)) x ∂μ) = μ.real S := by
  refine ⟨⟨measurable_const.indicator hS,fun x => ?_⟩,?_⟩
  · by_cases h : x ∈ S <;> simp [h]
  rw [setIntegral_indicator hS,Set.inter_eq_self_of_subset_right hs,
    setIntegral_const,smul_eq_mul,mul_one]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem ordinary {p : Params} {A : Set X} {B : Set Y} (h : fracOK μ ν W p A B) :
    OK μ ν W p A B := by
  intro S hs hS T ht hT hu hv
  obtain ⟨hf,he⟩ := indicator_test hS hs μ
  obtain ⟨hg,hd⟩ := indicator_test hT ht ν
  have hh := h _ _ hf hg (hu.trans_eq he.symm) (hv.trans_eq hd.symm)
  have hi : (fun z : X × Y => W z *
      (S.indicator (fun _ => (1:ℝ)) z.1 * T.indicator (fun _ => (1:ℝ)) z.2)) =
      (S ×ˢ T).indicator W := by
    funext z
    by_cases h₁ : z.1 ∈ S <;> by_cases h₂ : z.2 ∈ T <;> simp [Set.indicator,h₁,h₂]
  rw [he,hd,hi,edges,setIntegral_indicator (hS.prod hT),
    Set.inter_eq_self_of_subset_right (Set.prod_mono hs ht)] at hh
  exact hh
end Measured
end V2

#print axioms V2.Measured.indicator_test
#print axioms V2.Measured.ordinary
end
end RegularityTowerHeight
