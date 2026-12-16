import Papers.RegularityTowerHeight.PaperShores
import Mathlib.MeasureTheory.Function.L2Space

/- v2 §2.3. Actual L² scalar products and test mass bounds for arbitrary probability spaces. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

structure Trial (μ : Measure X) (ν : Measure Y) where
  f : X → ℝ
  g : Y → ℝ
  hf : Shores.Test f
  hg : Shores.Test g

omit [IsProbabilityMeasure μ] in
theorem scalar_inner {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]
  simp [RCLike.inner_apply,mul_comm]

omit [IsProbabilityMeasure μ] in
theorem mass_nonneg {f : X → ℝ} (hf : Shores.Test f) : 0 ≤ ∫ x, f x ∂μ :=
  integral_nonneg fun x => (hf.2 x).1

theorem meet_test {f g : X → ℝ} (hf : Shores.Test f) (hg : Shores.Test g) :
    0 ≤ (∫ x, f x * g x ∂μ) ∧ (∫ x, f x * g x ∂μ) ≤ ∫ x, f x ∂μ := by
  have h (x) : f x * g x ≤ f x := mul_le_of_le_one_right (hf.2 x).1 (hg.2 x).2
  have hh (x) := mul_nonneg (hf.2 x).1 (hg.2 x).1
  exact ⟨integral_nonneg hh,integral_mono
    (Shores.bounded_int (hf.1.mul hg.1) (fun x => ⟨hh x,(h x).trans (hf.2 x).2⟩) μ)
    (Shores.bounded_int hf.1 hf.2 μ) h⟩

theorem meet_sq {f g : X → ℝ} (hf : Shores.Test f) (hg : Shores.Test g) :
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  obtain ⟨hn,h₁⟩ := meet_test (μ := μ) hf hg
  have h₂ := (meet_test (μ := μ) hg hf).2
  simp_rw [mul_comm (g _) (f _)] at h₂
  rw [sq]
  exact mul_le_mul h₁ h₂ hn (mass_nonneg hf)
end V2

#print axioms V2.scalar_inner
#print axioms V2.meet_test
#print axioms V2.meet_sq
end
end RegularityTowerHeight
