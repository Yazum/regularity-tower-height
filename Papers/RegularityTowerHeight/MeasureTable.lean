import Papers.RegularityTowerHeight.ShoreJoint
import Papers.RegularityTowerHeight.Paint

/- v2 §§1.4, 5.1. Set cuts, joint laws of finite observations, and the two directions of block evaluation. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype I] [Fintype J] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : X → I} {σ : Y → J} {W V : X × Y → ℝ} {D : I × J → ℝ}
    {A S : Set X} {B T : Set Y} {ξ : ℝ}

def Close (μ : Measure X) (ν : Measure Y) (W V : X × Y → ℝ) (ξ : ℝ) :=
  ∀ S T, MeasurableSet S → MeasurableSet T →
    |edges μ ν W S T - edges μ ν V S T| ≤ ξ

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Close.trans {U : X × Y → ℝ} {η : ℝ}
    (h : Close μ ν W V ξ) (k : Close μ ν V U η) : Close μ ν W U (ξ+η) :=
  fun S T hS hT => (abs_sub_le _ (edges μ ν V S T) _).trans (add_le_add (h S T hS hT) (k S T hS hT))

theorem pull_edges (hπ : Visible π) (hσ : Visible σ)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hd : Bounded D) :
    edges μ ν (pull D π σ) S T =
      RegularityTowerHeight.volume (tensor (lump μ π S) (lump ν σ T)) D := by
  have hw : Kernel (pull D π σ) := ⟨((hπ.pair hσ).test hd).1,fun _ => hd _⟩
  have he := (hπ.pair hσ).eval (μ := μ.prod ν) (hS.prod hT) D
    (bounded_int hw.meas hw.bounds (μ.prod ν))
  simp only [lump_pair] at he
  exact he

theorem split_edges (h : Kernel W) (hπ : Visible π) (hσ : Visible σ)
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    edges μ ν W S T = ∑ i, ∑ j, edges μ ν W (fibre π S i) (fibre σ T j) := by
  rw [← h.rows μ ν (hπ.split hS) T]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [← edge_flip μ ν W (fibre π S i)]
  exact (h.flip.rows ν μ (hσ.split hT) _).symm

theorem density_bounds (h : Kernel W) (A : Set X) (B : Set Y) :
    0 ≤ Shores.density μ ν W A B ∧ Shores.density μ ν W A B ≤ 1 := by
  have hb := h.edge_bounds μ ν A B
  exact ⟨div_nonneg hb.1 (hb.1.trans hb.2),div_le_one_of_le₀ hb.2 (hb.1.trans hb.2)⟩

theorem density_eval (h : Kernel W) (A : Set X) (B : Set Y) :
    μ.real A * ν.real B * Shores.density μ ν W A B = edges μ ν W A B :=
  restore (h.edge_bounds μ ν A B)
end Measured
end V2

#print axioms V2.Measured.Close.trans
#print axioms V2.Measured.pull_edges
#print axioms V2.Measured.split_edges
#print axioms V2.Measured.density_eval
end
end RegularityTowerHeight
