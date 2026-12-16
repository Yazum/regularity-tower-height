import Papers.RegularityTowerHeight.MeasureProbe

/- v2 (2.1). Test the whole opposite cell and the positive part of the signed row deviation. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m n : ℕ} (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : X × Y → ℝ} (P : Partition X m) (Q : Partition Y n) {ξ : ℝ}
variable (A : Set X) (B : Set Y)

def deviation (W : X × Y → ℝ) (A : Set X) (B : Set Y) (x : X) :=
  across ν W B x - Shores.density μ ν W A B * ν.real B

def lOne (W : X × Y → ℝ) (A : Set X) (B : Set Y) :=
  ∫ x in A, |deviation μ ν W A B x| ∂μ

theorem deviation_int (h : Kernel W) : Integrable (deviation μ ν W A B) μ :=
  (h.across_int μ ν B).sub (integrable_const _)

theorem deviation_eq (h : Kernel W) (S : Set X) :
    (∫ x in S, deviation μ ν W A B x ∂μ) =
      edges μ ν W S B - Shores.density μ ν W A B * (μ.real S * ν.real B) := by
  unfold deviation
  rw [MeasureTheory.integral_sub (h.across_int μ ν B).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,← h.edge_eval]
  ring

theorem probe_deviation (h : Kernel W) (S : Set X) (hs : S ⊆ A)
    (hm : MeasurableSet S) (hb : MeasurableSet B) :
    Probe.score ν μ (fun z => W z.swap)
      (⟨B,S,Set.Subset.rfl,hs,hb,hm⟩ : Probe B A) =
      |∫ x in S, deviation μ ν W A B x ∂μ| := by
  rw [Probe.score_eq ν μ h.flip,deviation_eq μ ν A B h]
  dsimp only
  rw [edge_flip,edge_flip]
  have hd : edges μ ν W A B / μ.real A = Shores.density μ ν W A B * ν.real B := by
    have hh := h.flip.slice_ratio ν μ B A
    unfold Shores.density at hh ⊢
    change edges ν μ (fun z => W z.swap) B A / μ.real A =
      edges ν μ (fun z => W z.swap) B A / _ * _ at hh
    rw [edge_flip,mul_comm (ν.real B)] at hh
    exact hh
  rw [hd]
  congr 2
  ring

theorem signed_part (h : Kernel W) (hA : MeasurableSet A) :
    ∃ S ⊆ A, MeasurableSet S ∧
      lOne μ ν W A B ≤ 2 * |∫ x in S, deviation μ ν W A B x ∂μ| := by
  let f := deviation μ ν W A B
  have hf : Measurable f := (h.across_meas ν B).sub measurable_const
  let S := A ∩ {x | 0 ≤ f x}
  have hs : S ⊆ A := Set.inter_subset_left
  have hm : MeasurableSet S := hA.inter (measurableSet_le measurable_const hf)
  have hi : Integrable f μ := deviation_int μ ν A B h
  have ha : (∫ x in A, f x ∂μ) = 0 := by
    have ht := restore (h.edge_bounds μ ν A B)
    rw [deviation_eq μ ν A B h,mul_comm (Shores.density _ _ _ _ _)]
    exact sub_eq_zero.mpr ht.symm
  have h₁ : (∫ x in S, |f x| ∂μ) = ∫ x in S, f x ∂μ := by
    apply setIntegral_congr_fun hm
    exact fun x hx => abs_of_nonneg hx.2
  have h₂ : (∫ x in A \ S, |f x| ∂μ) = -(∫ x in A \ S, f x ∂μ) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun (hA.diff hm)
    exact fun x hx => abs_of_neg (lt_of_not_ge fun he => hx.2 ⟨hx.1,he⟩)
  rw [setIntegral_diff hm hi.abs.integrableOn hs,setIntegral_diff hm hi.integrableOn hs,
    ha,h₁] at h₂
  refine ⟨S,hs,hm,?_⟩
  change (∫ x in A, |f x| ∂μ) ≤ 2 * |∫ x in S, f x ∂μ|
  linarith only [h₂,le_abs_self (∫ x in S, f x ∂μ)]
end Measured
end V2

#print axioms V2.Measured.deviation_eq
#print axioms V2.Measured.probe_deviation
#print axioms V2.Measured.signed_part
end
end RegularityTowerHeight
