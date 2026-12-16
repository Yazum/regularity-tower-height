import Papers.RegularityTowerHeight.MeasureSign

/- v2 (2.1). Identify the squared projection gap before bounding it by the absolute deviation. -/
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

theorem deviation_algebra {m x d : ℝ} (h : 0 ≤ x ∧ x ≤ m) (hd : 0 ≤ d ∧ d ≤ 1) :
    quad m x - (2*d*x - d^2*m) = quad m (x - d*m) ∧
    quad m (x - d*m) ≤ |x - d*m| := by
  have hm := h.1.trans h.2
  have he : |x-d*m| ≤ m := by
    have hh := mul_le_of_le_one_left hm hd.2
    exact abs_le.mpr ⟨by linarith, by linarith [mul_nonneg hd.1 hm]⟩
  have hb : quad m (x-d*m) = quad m |x-d*m| := by
    unfold quad
    rw [← mul_div_assoc,← mul_div_assoc,← sq,← sq,sq_abs]
  refine ⟨?_,hb.trans_le (mul_le_of_le_one_right (abs_nonneg _)
    (div_le_one_of_le₀ he hm))⟩
  rcases hm.eq_or_lt with hx | hx
  · have hy : x = 0 := le_antisymm (h.2.trans_eq hx.symm) h.1
    simp [quad,← hx,hy]
  unfold quad
  field_simp
  ring

theorem deviation_square (h : Kernel W) :
    columnEnergy μ ν W A B - blockEnergy μ ν W A B =
      (∫ x in A, quad (ν.real B) (deviation μ ν W A B x) ∂μ) ∧
    columnEnergy μ ν W A B - blockEnergy μ ν W A B ≤ lOne μ ν W A B := by
  let d := Shores.density μ ν W A B
  let F := fun x => quad (ν.real B) (across ν W B x)
  let G := fun x => 2*d*across ν W B x - d^2*ν.real B
  have ha := h.edge_bounds μ ν A B
  have hd : 0 ≤ d ∧ d ≤ 1 := ⟨div_nonneg ha.1 (ha.1.trans ha.2),
    div_le_one_of_le₀ ha.2 (ha.1.trans ha.2)⟩
  have hf : Integrable F (μ.restrict A) := (h.col_int μ ν B).integrableOn
  have hg : Integrable G (μ.restrict A) :=
    ((h.across_int μ ν B).integrableOn.const_mul _).sub (integrable_const _)
  have he : (∫ x in A, G x ∂μ) = blockEnergy μ ν W A B := by
    unfold G
    rw [MeasureTheory.integral_sub ((h.across_int μ ν B).integrableOn.const_mul _)
      (integrable_const _),integral_const_mul,setIntegral_const,smul_eq_mul,← h.edge_eval]
    change 2*d*_ - _ = quad _ _
    refine Eq.trans ?_ (tangent_eq ha)
    change 2*d*_ - _ = 2*d*_ - d^2*_
    ring
  have he' : columnEnergy μ ν W A B - blockEnergy μ ν W A B =
      ∫ x in A, F x - G x ∂μ := by rw [MeasureTheory.integral_sub hf hg,he];rfl
  rw [he']
  constructor
  · exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      (deviation_algebra (h.across_bounds ν B x) hd).1)
  · exact integral_mono (hf.sub hg) (deviation_int μ ν A B h).abs.integrableOn fun x =>
      (deviation_algebra (h.across_bounds ν B x) hd).1.trans_le
        (deviation_algebra (h.across_bounds ν B x) hd).2
end Measured
end V2

#print axioms V2.Measured.deviation_algebra
#print axioms V2.Measured.deviation_square
end
end RegularityTowerHeight
