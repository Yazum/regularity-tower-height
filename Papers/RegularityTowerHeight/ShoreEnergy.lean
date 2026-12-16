import Papers.RegularityTowerHeight.ShoreKernel

/- §78. Energy monotonicity, and the gain for the outer row step. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {W : X × Y → ℝ} (h : Kernel W)
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [Fintype I]

theorem edge_flip (W : X × Y → ℝ) (A : Set X) (B : Set Y) :
    edges ν μ (fun z => W z.swap) B A = edges μ ν W A B :=
  setIntegral_prod_swap A B W

theorem energy_flip (W : X × Y → ℝ) (A : Set X) (B : Set Y) :
    blockEnergy ν μ (fun z => W z.swap) B A = blockEnergy μ ν W A B := by
  rw [blockEnergy,edge_flip,mul_comm,blockEnergy]

include h
theorem Kernel.rows {A : Set X} {s : I → Set X} (hs : Split A s) (B : Set Y) :
    ∑ i, edges μ ν W (s i) B = edges μ ν W A B := by
  simp_rw [h.edge_eval]
  exact hs.integral (h.across_int μ ν B)

theorem Kernel.columns {B : Set Y} {s : I → Set Y} (hs : Split B s) (x : X) :
    ∑ i, across ν W (s i) x = across ν W B x :=
  hs.integral (bounded_int (h.slice x) (fun y => h.bounds (x,y)) ν)

theorem Kernel.rows_mono {A : Set X} {s : I → Set X} (hs : Split A s) (B : Set Y) :
    blockEnergy μ ν W A B ≤ ∑ i, blockEnergy μ ν W (s i) B :=
  quad_le_sum (w := fun i => μ.real (s i) * ν.real B) (f := fun i => edges μ ν W (s i) B)
    (fun i => h.edge_bounds μ ν (s i) B) (h.edge_bounds μ ν A B)
    (by rw [← sum_mul,hs.mass]) (h.rows μ ν hs B)

theorem Kernel.columns_mono {B : Set Y} {s : I → Set Y} (hs : Split B s) (A : Set X) :
    blockEnergy μ ν W A B ≤ ∑ i, blockEnergy μ ν W A (s i) := by
  have he := h.flip.rows_mono ν μ hs A
  simpa only [energy_flip] using he

theorem Kernel.col_mono {B : Set Y} {s : I → Set Y} (hs : Split B s) (A : Set X) :
    columnEnergy μ ν W A B ≤ ∑ i, columnEnergy μ ν W A (s i) := by
  unfold columnEnergy
  have hi (i : I) : Integrable (fun x => quad (ν.real (s i)) (across ν W (s i) x))
      (μ.restrict A) := (h.col_int μ ν (s i)).integrableOn
  rw [← integral_finsetSum univ (fun i _ => hi i)]
  exact integral_mono (h.col_int μ ν B).integrableOn
    (integrable_finsetSum _ (fun i _ => hi i)) fun x =>
      quad_le_sum (w := fun i => ν.real (s i)) (f := fun i => across ν W (s i) x)
        (fun i => h.across_bounds ν (s i) x) (h.across_bounds ν B x)
        (hs.mass ν) (h.columns ν hs x)

theorem Kernel.row_gain [DecidableEq I] {A : Set X} {B : Set Y} {U : I → Set X}
    (hs : Split A (atom A U)) (i : I) (hu : U i ⊆ A) {e : ℝ} (he : 0 ≤ e)
    (hd : e ≤ |density μ ν W (U i) B - density μ ν W A B|) :
    blockEnergy μ ν W A B + e^2 * (μ.real (U i) * ν.real B) ≤
      ∑ w, blockEnergy μ ν W (atom A U w) B := by
  have hq := hs.bit i hu
  have ht := quad_gain (w := fun j => μ.real (atom A U j) * ν.real B)
    (f := fun j => edges μ ν W (atom A U j) B) (fun j => h.edge_bounds μ ν (atom A U j) B)
    (h.edge_bounds μ ν A B) (by rw [← sum_mul,hs.mass]) (h.rows μ ν hs B)
    (fun j => j i = true) (a := μ.real (U i) * ν.real B)
    (by rw [← sum_mul,hq.mass]) (h.rows μ ν hq B)
    (density μ ν W (U i) B - density μ ν W A B)
  exact le_trans (add_le_add le_rfl (gain_sq (h.edge_bounds μ ν (U i) B) he hd)) ht

end Shores

#print axioms Shores.Kernel.rows_mono
#print axioms Shores.Kernel.columns_mono
#print axioms Shores.Kernel.col_mono
#print axioms Shores.Kernel.row_gain
end
end RegularityTowerHeight
