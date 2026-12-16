import Papers.RegularityTowerHeight.TopSlice

/- §2.1. Optimize a linear test by taking a top slice. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem Test.int {f : X → ℝ} (h : Test f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ := bounded_int h.1 h.2 μ

theorem Test.size {f : X → ℝ} (h : Test f) (μ : Measure X) [IsFiniteMeasure μ] (A : Set X) :
    0 ≤ (∫ x in A, f x ∂μ) ∧ (∫ x in A, f x ∂μ) ≤ μ.real A := by
  simpa only [mul_one] using set_bounds h.1 h.2 μ A

theorem bathtub (hμ : Divisible μ) {A : Set X} (hA : MeasurableSet A)
    {f F : X → ℝ} (hf : Test f) (hF : Measurable F)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ x, |F x| ≤ c) :
    ∃ S ⊆ A, MeasurableSet S ∧ μ.real S = (∫ x in A, f x ∂μ) ∧
      (∫ x in A, f x * F x ∂μ) ≤ ∫ x in S, F x ∂μ := by
  obtain ⟨t,S,hs,hm,hu,hv⟩ := top_slice hμ hA hF hc hb (hf.size μ A).1 (hf.size μ A).2
  have ha : S ⊆ A := fun x hx => (hv hx).1
  refine ⟨S,ha,hs,hm,?_⟩
  have hi : Integrable F μ := (integrable_const c).mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs];exact hb x)
  have hfi : Integrable (fun x => f x * F x) μ := hi.bdd_mul hf.1.aestronglyMeasurable
    (c := 1) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hf.2 x).1];exact (hf.2 x).2)
  have hi' : Integrable (fun x => F x - t) μ := hi.sub (integrable_const _)
  have hl : Integrable (fun x => f x * F x - f x * t) μ :=
    hfi.sub ((hf.int μ).mul_const _)
  have ht : ∀ x ∈ A, f x * F x - f x * t ≤ S.indicator (fun y => F y - t) x := by
    intro x hx
    rw [← mul_sub]
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (hv h).2) (hf.2 x).2
    rw [Set.indicator_of_notMem h]
    exact mul_nonpos_of_nonneg_of_nonpos (hf.2 x).1
      (sub_nonpos.mpr (le_of_not_gt fun h' => h (hu ⟨hx,h'⟩)))
  have hk := setIntegral_mono_on hl.integrableOn (hi'.indicator hs).integrableOn hA ht
  rw [setIntegral_indicator hs,Set.inter_eq_self_of_subset_right ha,
    MeasureTheory.integral_sub hfi.integrableOn ((hf.int μ).mul_const t).integrableOn,
    integral_mul_const,MeasureTheory.integral_sub hi.integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,hm] at hk
  linarith only [hk]

end Shores

#print axioms Shores.bathtub
end
end RegularityTowerHeight
