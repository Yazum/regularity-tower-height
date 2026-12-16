import Papers.RegularityTowerHeight.ShoreSplit
import Papers.RegularityTowerHeight.ShoreQuadratic

/- §78. Both energies on arbitrary probability spaces. The first averages
over both variables. The second retains the entire row variable. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure Kernel (W : X × Y → ℝ) : Prop where
  meas : Measurable W
  bounds : ∀ z, 0 ≤ W z ∧ W z ≤ 1

variable {W : X × Y → ℝ} (h : Kernel W)

def across (ν : Measure Y) (W : X × Y → ℝ) (B : Set Y) (x : X) :=
  ∫ y in B, W (x,y) ∂ν

def edges (μ : Measure X) (ν : Measure Y) (W : X × Y → ℝ) (A : Set X) (B : Set Y) :=
  ∫ z in A ×ˢ B, W z ∂(μ.prod ν)

def blockEnergy (μ : Measure X) (ν : Measure Y) (W : X × Y → ℝ) (A : Set X) (B : Set Y) :=
  quad (μ.real A * ν.real B) (edges μ ν W A B)

def columnEnergy (μ : Measure X) (ν : Measure Y) (W : X × Y → ℝ) (A : Set X) (B : Set Y) :=
  ∫ x in A, quad (ν.real B) (across ν W B x) ∂μ

theorem bounded_int {Z : Type*} [MeasurableSpace Z] {f : Z → ℝ} {c : ℝ}
    (hf : Measurable f) (hc : ∀ z, 0 ≤ f z ∧ f z ≤ c)
    (α : Measure Z) [IsFiniteMeasure α] : Integrable f α :=
  (integrable_const c).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun z =>
    by rw [Real.norm_eq_abs,abs_of_nonneg (hc z).1]; exact (hc z).2)

theorem set_bounds {Z : Type*} [MeasurableSpace Z] {f : Z → ℝ} {c : ℝ}
    (hf : Measurable f) (hc : ∀ z, 0 ≤ f z ∧ f z ≤ c)
    (α : Measure Z) [IsFiniteMeasure α] (S : Set Z) :
    0 ≤ (∫ z in S, f z ∂α) ∧ (∫ z in S, f z ∂α) ≤ α.real S * c := by
  refine ⟨integral_nonneg fun z => (hc z).1,?_⟩
  refine (integral_mono (bounded_int hf hc _) (integrable_const c) (fun z => (hc z).2)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]

include h
theorem Kernel.flip : Kernel (fun z : Y × X => W z.swap) :=
  ⟨h.meas.comp measurable_swap,fun _ => h.bounds _⟩

theorem Kernel.slice (x : X) : Measurable fun y => W (x,y) :=
  h.meas.comp (measurable_const.prodMk measurable_id)

theorem Kernel.across_meas (ν : Measure Y) [IsProbabilityMeasure ν] (B : Set Y) :
    Measurable (across ν W B) := by
  exact (h.meas.stronglyMeasurable.integral_prod_right' (ν := ν.restrict B)).measurable

theorem Kernel.across_bounds (ν : Measure Y) [IsProbabilityMeasure ν] (B : Set Y) (x : X) :
    0 ≤ across ν W B x ∧ across ν W B x ≤ ν.real B := by
  simpa only [mul_one] using set_bounds (h.slice x) (fun y => h.bounds (x,y)) ν B

theorem Kernel.across_int (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (B : Set Y) :
    Integrable (across ν W B) μ :=
  bounded_int (h.across_meas ν B) (h.across_bounds ν B) μ

theorem Kernel.edge_eval (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Set X) (B : Set Y) :
    edges μ ν W A B = ∫ x in A, across ν W B x ∂μ :=
  setIntegral_prod W (bounded_int h.meas h.bounds _).integrableOn

theorem Kernel.edge_bounds (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Set X) (B : Set Y) :
    0 ≤ edges μ ν W A B ∧ edges μ ν W A B ≤ μ.real A * ν.real B := by
  rw [h.edge_eval]
  exact set_bounds (h.across_meas ν B) (h.across_bounds ν B) μ A

theorem Kernel.col_meas (ν : Measure Y) [IsProbabilityMeasure ν] (B : Set Y) :
    Measurable fun x => quad (ν.real B) (across ν W B x) :=
  (h.across_meas ν B).mul ((h.across_meas ν B).div measurable_const)

theorem Kernel.col_int (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (B : Set Y) :
    Integrable (fun x => quad (ν.real B) (across ν W B x)) μ :=
  bounded_int (h.col_meas ν B) (fun x => quad_bounds (h.across_bounds ν B x)) μ

theorem Kernel.col_bounds (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Set X) (B : Set Y) :
    0 ≤ columnEnergy μ ν W A B ∧ columnEnergy μ ν W A B ≤ μ.real A * ν.real B :=
  set_bounds (h.col_meas ν B) (fun x => quad_bounds (h.across_bounds ν B x)) μ A

theorem Kernel.block_bounds (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Set X) (B : Set Y) :
    0 ≤ blockEnergy μ ν W A B ∧ blockEnergy μ ν W A B ≤ μ.real A * ν.real B :=
  quad_bounds (h.edge_bounds μ ν A B)

end Shores

#print axioms Shores.Kernel.edge_eval
#print axioms Shores.Kernel.col_bounds
#print axioms Shores.Kernel.block_bounds
end
end RegularityTowerHeight
