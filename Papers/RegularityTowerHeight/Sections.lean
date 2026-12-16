import Papers.RegularityTowerHeight.MeasureTable
import Papers.RegularityTowerHeight.ShoreWeightedUpper

/- v2 §5.1. Cut accuracy persists with independent auxiliary coordinates by slicing each shore. -/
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

def leftLift (W : X × Y → ℝ) (z : (X × I) × Y) := W (z.1.1,z.2)

theorem left_kernel (h : Kernel W) : Kernel (leftLift W) :=
  ⟨h.meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd),fun _ => h.bounds _⟩

theorem Close.flip (h : Close μ ν W V ξ) :
    Close ν μ (fun z => W z.swap) (fun z => V z.swap) ξ := by
  intro S T hS hT
  rw [edge_flip,edge_flip]
  exact h T S hT hS

theorem sections (h : Kernel W) {A : Set (X × I)} (hA : MeasurableSet A)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (B : Set Y) :
    let g := fun t : I => edges μ ν W {x | (x,t) ∈ A} B
    edges (enlarged μ) ν (leftLift W) A B = ∫ t, g t ∧ Integrable g := by
  let F := fun z : X × I => across ν W B z.1
  have hi : Integrable (A.indicator F) (μ.prod (MeasureTheory.volume : Measure I)) :=
    (bounded_int ((h.across_meas ν B).comp measurable_fst)
      (fun z => h.across_bounds ν B z.1) _).indicator hA
  have he (t : I) : edges μ ν W {x | (x,t) ∈ A} B =
      ∫ x, A.indicator F (x,t) ∂μ := by
    have hm : MeasurableSet {x | (x,t) ∈ A} := hA.preimage (measurable_id.prodMk (measurable_const (a := t)))
    rw [h.edge_eval,← integral_indicator hm]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by simp [Set.indicator,F]
  dsimp only
  simp_rw [he]
  refine ⟨?_,hi.integral_prod_right⟩
  rw [← integral_prod_symm _ hi,integral_indicator hA,(left_kernel h).edge_eval]
  rfl

theorem Close.left (h : Close μ ν W V ξ) (hw : Kernel W) (hv : Kernel V) :
    Close (enlarged μ) ν (leftLift W) (leftLift V) ξ := by
  intro A B hA hB
  obtain ⟨hw',iw⟩ := sections hw hA μ ν B
  obtain ⟨hv',iv⟩ := sections hv hA μ ν B
  rw [hw',hv',← MeasureTheory.integral_sub iw iv,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (iw.sub iv).norm
    (integrable_const ξ) ?_).trans_eq (by simp))
  intro t
  simp only [Pi.sub_apply,Real.norm_eq_abs]
  exact h {x | (x,t) ∈ A} B (hA.preimage (measurable_id.prodMk (measurable_const (a := t)))) hB

theorem Close.aux (h : Close μ ν W V ξ) (hw : Kernel W) (hv : Kernel V) :
    Close (enlarged μ) (enlarged ν) (ignoreAux W) (ignoreAux V) ξ :=
  (((h.left hw hv).flip).left (left_kernel hw).flip (left_kernel hv).flip).flip
end Measured
end V2

#print axioms V2.Measured.sections
#print axioms V2.Measured.Close.aux
end
end RegularityTowerHeight
