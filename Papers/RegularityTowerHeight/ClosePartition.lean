import Papers.RegularityTowerHeight.MeasureTable

/- A finite-table approximation for passing the v2 common upper bound to general probability spaces. -/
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
theorem cell_error {t : ℝ} (ht : 0 < t) (h : Kernel W)
    (hs : S ⊆ A) (ht' : T ⊆ B) (hS : MeasurableSet S) (hT : MeasurableSet T) :
    |edges μ ν W S T - μ.real S * ν.real T * Shores.density μ ν W A B| ≤
      t*(μ.real A*ν.real B) +
        if OK μ ν W (equalParams t) A B then 0 else μ.real A*ν.real B := by
  have hh := density_bounds (μ := μ) (ν := ν) h S T
  have hk := density_bounds (μ := μ) (ν := ν) h A B
  have hh' : |Shores.density μ ν W S T - Shores.density μ ν W A B| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
  have h0 : 0 ≤ μ.real S * ν.real T := mul_nonneg measureReal_nonneg measureReal_nonneg
  have h1 := mul_le_mul (measureReal_mono hs (μ := μ)) (measureReal_mono ht' (μ := ν))
    measureReal_nonneg measureReal_nonneg
  have h2 := mul_le_of_le_one_right h0 hh'
  rw [← density_eval h S T,← mul_sub,abs_mul,abs_of_nonneg h0]
  split
  · rename_i ho
    rw [add_zero]
    rcases le_or_gt (t*μ.real A) (μ.real S) with ha|ha
    · rcases le_or_gt (t*ν.real B) (ν.real T) with hb|hb
      · rw [mul_comm t];exact mul_le_mul h1 (ho S hs hS T ht' hT ha hb)
          (abs_nonneg _) (mul_nonneg measureReal_nonneg measureReal_nonneg)
      rw [mul_left_comm]
      exact h2.trans (mul_le_mul (measureReal_mono hs) hb.le measureReal_nonneg measureReal_nonneg)
    rw [← mul_assoc]
    exact h2.trans (mul_le_mul ha.le (measureReal_mono ht') measureReal_nonneg
      (mul_nonneg ht.le measureReal_nonneg))
  · exact (h2.trans h1).trans (le_add_of_nonneg_left
      (mul_nonneg ht.le (mul_nonneg measureReal_nonneg measureReal_nonneg)))

theorem close_partition {t : ℝ} (ht : 0 < t) (h : Kernel W)
    {m n : ℕ} (P : Partition X m) (Q : Partition Y n)
    (hb : Shores.weight μ ν W (equalParams t) P Q ≤ t) :
    ∃ (π : X → Fin m) (σ : Y → Fin n) (D : Fin m × Fin n → ℝ),
      Visible π ∧ Visible σ ∧ Bounded D ∧ Close μ ν W (pull D π σ) (2*t) := by
  obtain ⟨a,ha,ea⟩ := tag P.split
  obtain ⟨b,hh,eb⟩ := tag Q.split
  let D := fun z : Fin m × Fin n => Shores.density μ ν W (P.cell z.1) (Q.cell z.2)
  have hd : Bounded D := fun _ => density_bounds h _ _
  refine ⟨a,b,D,ha,hh,hd,?_⟩
  intro S T hS hT
  rw [split_edges h ha hh hS hT,pull_edges ha hh hS hT hd]
  unfold RegularityTowerHeight.volume tensor
  rw [Fintype.sum_prod_type,← sum_sub_distrib]
  have hi (i) : fibre a S i ⊆ P.cell i := fun x hx => by rw [← ea]; exact hx.2
  have hj (j) : fibre b T j ⊆ Q.cell j := fun x hx => by rw [← eb]; exact hx.2
  simp_rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
      cell_error (μ := μ) (ν := ν) ht h (hi i) (hj j)
        ((ha.split hS).measurable i) ((hh.split hT).measurable j))).trans ?_)
  · simp only [sum_add_distrib,← mul_sum]
    have hm := total_mass P Q μ ν
    simp only [total,← mul_sum] at hm
    unfold Shores.weight at hb
    rw [hm,mul_one]
    linarith
end Measured
end V2

#print axioms V2.Measured.cell_error
#print axioms V2.Measured.close_partition
end
end RegularityTowerHeight
