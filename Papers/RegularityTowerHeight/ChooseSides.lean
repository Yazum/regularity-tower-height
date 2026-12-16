import Papers.RegularityTowerHeight.Bathtub
import Papers.RegularityTowerHeight.ShoreEnergy

/- §2.1. Preserve both test masses, optimizing first rows then columns. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {W : X × Y → ℝ} {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set X} {B : Set Y} {f : X → ℝ} {g : Y → ℝ}

theorem Kernel.leftTest (h : Kernel W) (hf : Test f) :
    Kernel (fun z => W z * f z.1) := by
  refine ⟨h.meas.mul (hf.1.comp measurable_fst),fun z =>
    ⟨mul_nonneg (h.bounds z).1 (hf.2 _).1,?_⟩⟩
  exact (mul_le_of_le_one_right (h.bounds _).1 (hf.2 _).2).trans (h.bounds _).2

theorem Kernel.rightTest (h : Kernel W) (hg : Test g) :
    Kernel (fun z => W z * g z.2) := (h.flip.leftTest hg).flip

theorem Kernel.choose_side (h : Kernel W) (hμ : Divisible μ) (hA : MeasurableSet A)
    (hf : Test f) (ν : Measure Y) [IsProbabilityMeasure ν] (B : Set Y) (c : ℝ) :
    ∃ S ⊆ A, MeasurableSet S ∧ μ.real S = (∫ x in A, f x ∂μ) ∧
      c * edges μ ν (fun z => W z * f z.1) A B ≤ c * edges μ ν W S B := by
  have hb (x : X) : |c * across ν W B x| ≤ |c| * ν.real B := by
    rw [abs_mul,abs_of_nonneg (h.across_bounds ν B x).1]
    exact mul_le_mul_of_nonneg_left (h.across_bounds ν B x).2 (abs_nonneg c)
  obtain ⟨S,ha,hs,hm,ht⟩ := bathtub hμ hA hf
    (measurable_const.mul (h.across_meas ν B)) (by positivity) hb
  refine ⟨S,ha,hs,hm,?_⟩
  rw [(h.leftTest hf).edge_eval,h.edge_eval,← integral_const_mul,← integral_const_mul]
  apply le_trans _ ht
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with x
  unfold across
  simp only [integral_mul_const]
  ring

theorem Kernel.choose_both (h : Kernel W) (hμ : Divisible μ) (hν : Divisible ν)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hf : Test f) (hg : Test g) (c : ℝ) :
    ∃ S ⊆ A, MeasurableSet S ∧ μ.real S = (∫ x in A, f x ∂μ) ∧
      ∃ T ⊆ B, MeasurableSet T ∧ ν.real T = (∫ y in B, g y ∂ν) ∧
        c * edges μ ν (fun z => W z * (f z.1 * g z.2)) A B ≤ c * edges μ ν W S T := by
  obtain ⟨S,ha,hs,hm,ht⟩ := (h.rightTest hg).choose_side hμ hA hf ν B c
  obtain ⟨T,hb,ht',hn,hv⟩ := h.flip.choose_side hν hB hg μ S c
  refine ⟨S,ha,hs,hm,T,hb,ht',hn,?_⟩
  rw [← edge_flip μ ν W S T]
  apply le_trans _ hv
  rw [← edge_flip μ ν (fun z => W z * g z.2) S B] at ht
  simpa only [Prod.fst_swap,Prod.snd_swap,mul_assoc,mul_comm (g _) (f _)] using ht

end Shores

#print axioms Shores.Kernel.choose_side
#print axioms Shores.Kernel.choose_both
end
end RegularityTowerHeight
