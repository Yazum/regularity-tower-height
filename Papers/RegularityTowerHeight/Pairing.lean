import Papers.RegularityTowerHeight.SignedGram

/- v2 Lemma 2.2. Include zero masses as well as tests with both masses positive. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {D : X × Y → ℝ} {a b : ℝ}

namespace Trial
variable (T : Trial μ ν)
def pairing (D : X × Y → ℝ) := ∫ z, D z * T.raw z ∂μ.prod ν

theorem null_test (hd : MemLp D 2 (μ.prod ν)) (he : T.left = 0 ∨ T.right = 0) :
    T.pairing D = 0 := by
  have h := real_inner_mul_inner_self_le (hd.toLp D) (T.sq_int.toLp T.raw)
  rw [T.raw_inner,scalar_inner hd T.sq_int] at h
  have hz : (∫ x, T.f x * T.f x ∂μ)*(∫ y, T.g y * T.g y ∂ν) = 0 := by
    rcases he with he|he
    · have h₁ := meet_test (μ := μ) T.hf T.hf
      rw [le_antisymm (h₁.2.trans he.le) h₁.1,zero_mul]
    have h₁ := meet_test (μ := ν) T.hg T.hg
    rw [le_antisymm (h₁.2.trans he.le) h₁.1,mul_zero]
  rw [hz,mul_zero] at h
  unfold pairing
  nlinarith only [h]

theorem paired_bound (hd : MemLp D 2 (μ.prod ν)) (ha : 0 < a) (hb : 0 < b)
    (hf : T.left ≤ a) (hg : T.right ≤ b) :
    (T.pairing D)^2 ≤ T.weight a b * lambdaSq μ ν D a b := by
  have hx : 0 ≤ T.left := mass_nonneg T.hf
  have hy : 0 ≤ T.right := mass_nonneg T.hg
  by_cases h : T.left = 0 ∨ T.right = 0
  · rw [T.null_test hd h,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (add_nonneg (mul_nonneg ha.le hy) (mul_nonneg hb.le hx))
      (lambda_nonneg hd ha hb)
  push Not at h
  have hfit : T.fits a b := ⟨lt_of_le_of_ne hx (Ne.symm h.1),hf,lt_of_le_of_ne hy (Ne.symm h.2),hg⟩
  have hw := T.weight_pos hfit
  have hv : (T.pairing D / Real.sqrt (T.weight a b))^2 ≤ lambdaSq μ ν D a b :=
    le_csSup (values_bound hd ha hb) ⟨T,hfit,rfl⟩
  rw [div_pow,Real.sq_sqrt hw.le,div_le_iff₀ hw,mul_comm] at hv
  exact hv
end Trial
end V2

#print axioms V2.Trial.null_test
#print axioms V2.Trial.paired_bound
end
end RegularityTowerHeight
