import Papers.RegularityTowerHeight.ShoreRow

/- v2 Lemma 2.1 for measurable kernels. One rectangle in each cell, with unnormalised error. -/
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

structure Probe (A : Set X) (B : Set Y) where
  S : Set X
  T : Set Y
  left : S ⊆ A
  right : T ⊆ B
  sm : MeasurableSet S
  tm : MeasurableSet T

variable {A : Set X} {B : Set Y}

def Probe.area (F : Probe A B) := μ.real F.S * ν.real F.T

def Probe.shift (W : X × Y → ℝ) (F : Probe A B) :=
  |Shores.density μ ν W F.S F.T - Shores.density μ ν W F.S B|

def Probe.score (W : X × Y → ℝ) (F : Probe A B) := F.shift μ ν W * F.area μ ν

def familyCut (W : X × Y → ℝ) (P : Partition X m) (Q : Partition Y n) (ξ : ℝ) :=
  ∀ F : ∀ j i, Probe (P.cell i) (Q.cell j),
    (∑ j, ∑ i, (F j i).score μ ν W) ≤ ξ

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Probe.area_pos (F : Probe A B) : 0 ≤ F.area μ ν :=
  mul_nonneg measureReal_nonneg measureReal_nonneg

theorem Probe.area_le (F : Probe A B) : F.area μ ν ≤ μ.real A * ν.real B :=
  mul_le_mul (measureReal_mono F.left) (measureReal_mono F.right) measureReal_nonneg measureReal_nonneg

theorem Probe.score_eq (h : Kernel W) (F : Probe A B) :
    F.score μ ν W = |edges μ ν W F.S F.T - edges μ ν W F.S B / ν.real B * ν.real F.T| := by
  have ha : F.area μ ν * Shores.density μ ν W F.S F.T = edges μ ν W F.S F.T :=
    restore (h.edge_bounds μ ν _ _)
  rw [Probe.score,Probe.shift,← abs_of_nonneg (F.area_pos μ ν),← abs_mul,
    sub_mul,mul_comm (Shores.density _ _ _ _ F.T),ha,h.slice_ratio]
  unfold Probe.area
  rw [mul_assoc (Shores.density μ ν W F.S B)]

theorem family_square (W : X × Y → ℝ)
    (F : ∀ j i, Probe (P.cell i) (Q.cell j)) :
    (∑ j, ∑ i, (F j i).score μ ν W)^2 ≤
      ∑ j, ∑ i, (F j i).shift μ ν W ^ 2 * (F j i).area μ ν := by
  let f : ∀ z : Fin n × Fin m, Probe (P.cell z.2) (Q.cell z.1) := fun z => F z.1 z.2
  let a := fun z => (f z).area μ ν
  let d := fun z => (f z).shift μ ν W
  have ha (z) : 0 ≤ a z := (f z).area_pos μ ν
  have h1 : ∑ z, a z ≤ 1 := by
    rw [Fintype.sum_prod_type]
    exact (sum_le_sum fun j _ => sum_le_sum fun i _ => (F j i).area_le μ ν).trans_eq
      (sum_comm.trans (total_mass P Q μ ν))
  have h2 (z) : 0 ≤ d z ^ 2 * a z := mul_nonneg (sq_nonneg _) (ha z)
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun z _ => ha z) (fun z _ => h2 z)
    (r := fun z => d z * a z) (fun z _ => by apply le_of_eq;ring)
  have hh := h.trans (mul_le_of_le_one_left (sum_nonneg fun z _ => h2 z) h1)
  simpa only [Fintype.sum_prod_type,d,a,f,Probe.score] using hh
end Measured
end V2

#print axioms V2.Measured.Probe.score_eq
#print axioms V2.Measured.family_square
end
end RegularityTowerHeight
