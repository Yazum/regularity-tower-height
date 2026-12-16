import Papers.RegularityTowerHeight.MeasureProbe
import Papers.RegularityTowerHeight.ChooseSides

/- v2 §§1.4 and 2.1. Indicators dominate fractional cut tests. No divisibility of the space is needed. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W V : X × Y → ℝ} {ξ : ℝ}
variable {A : Set X} {B : Set Y} {f : X → ℝ} {g : Y → ℝ}

theorem replace_le (h : Kernel W) (v : Kernel V) (hA : MeasurableSet A) (hf : Test f)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (B : Set Y) :
    ∃ S ⊆ A, MeasurableSet S ∧
      edges μ ν (fun z => W z * f z.1) A B - edges μ ν (fun z => V z * f z.1) A B ≤
      edges μ ν W S B - edges μ ν V S B := by
  let D := fun x => across ν W B x - across ν V B x
  have hi : Integrable D μ := (h.across_int μ ν B).sub (v.across_int μ ν B)
  let S := A ∩ {x | 0 ≤ D x}
  have hs : MeasurableSet S := hA.inter
    (measurableSet_le measurable_const ((h.across_meas ν B).sub (v.across_meas ν B)))
  refine ⟨S,Set.inter_subset_left,hs,?_⟩
  rw [(h.leftTest hf).edge_eval,(v.leftTest hf).edge_eval,h.edge_eval,v.edge_eval,
    ← MeasureTheory.integral_sub ((h.leftTest hf).across_int μ ν B).integrableOn
      ((v.leftTest hf).across_int μ ν B).integrableOn,
    ← MeasureTheory.integral_sub (h.across_int μ ν B).integrableOn (v.across_int μ ν B).integrableOn]
  have he : (∫ x in A, S.indicator D x ∂μ) = ∫ x in S, D x ∂μ := by
    rw [setIntegral_indicator hs,Set.inter_eq_self_of_subset_right
      (show S ⊆ A from Set.inter_subset_left)]
  refine le_trans ?_ he.le
  refine setIntegral_mono_on ((((h.leftTest hf).across_int μ ν B).sub
    ((v.leftTest hf).across_int μ ν B)).integrableOn) (hi.indicator hs).integrableOn hA ?_
  intro x hx
  simp only [across,integral_mul_const,← sub_mul]
  change D x * f x ≤ _
  by_cases hd : 0 ≤ D x
  · rw [Set.indicator_of_mem (show x ∈ S from ⟨hx,hd⟩)]
    exact mul_le_of_le_one_right hd (hf.2 x).2
  rw [Set.indicator_of_notMem (show x ∉ S from fun z => hd z.2)]
  exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hd) (hf.2 x).1

theorem replace_abs (h : Kernel W) (v : Kernel V) (hA : MeasurableSet A) (hf : Test f)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (B : Set Y) :
    ∃ S ⊆ A, MeasurableSet S ∧
      |edges μ ν (fun z => W z * f z.1) A B - edges μ ν (fun z => V z * f z.1) A B| ≤
      |edges μ ν W S B - edges μ ν V S B| := by
  rcases le_total (edges μ ν (fun z => V z * f z.1) A B) (edges μ ν (fun z => W z * f z.1) A B)
    with ht | ht
  · obtain ⟨S,hs,hm,he⟩ := replace_le h v hA hf μ ν B
    exact ⟨S,hs,hm,by rw [abs_of_nonneg (sub_nonneg.mpr ht)];exact he.trans (le_abs_self _)⟩
  obtain ⟨S,hs,hm,he⟩ := replace_le v h hA hf μ ν B
  refine ⟨S,hs,hm,?_⟩
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht),abs_sub_comm]
  exact he.trans (le_abs_self _)
end Measured
end V2

#print axioms V2.Measured.replace_le
#print axioms V2.Measured.replace_abs
end
end RegularityTowerHeight
