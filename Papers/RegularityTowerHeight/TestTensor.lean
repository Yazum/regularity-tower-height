import Papers.RegularityTowerHeight.GramTests

/- v2 §2.3. The tensor of a pair of fractional tests, normalized with actual masses. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

namespace Trial
variable (T U : Trial μ ν) {A B : ℝ}

def left := ∫ x, T.f x ∂μ
def right := ∫ y, T.g y ∂ν
def weight (A B : ℝ) := A*T.right+B*T.left
def fits (A B : ℝ) := 0 < T.left ∧ T.left ≤ A ∧ 0 < T.right ∧ T.right ≤ B
def raw (z : X × Y) := T.f z.1 * T.g z.2

theorem sq_int : MemLp T.raw 2 (μ.prod ν) := by
  refine memLp_of_bounded (a := 0) (b := 1) (Filter.Eventually.of_forall fun z => ?_)
    ((T.hf.1.comp measurable_fst).mul (T.hg.1.comp measurable_snd)).aestronglyMeasurable 2
  exact ⟨mul_nonneg (T.hf.2 z.1).1 (T.hg.2 z.2).1,
    (mul_le_of_le_one_right (T.hf.2 z.1).1 (T.hg.2 z.2).2).trans (T.hf.2 z.1).2⟩

def vector (A B : ℝ) : Lp ℝ 2 (μ.prod ν) :=
  (Real.sqrt (T.weight A B))⁻¹ • T.sq_int.toLp T.raw

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem weight_pos (h : T.fits A B) : 0 < T.weight A B :=
  add_pos (mul_pos (h.1.trans_le h.2.1) h.2.2.1)
    (mul_pos (h.2.2.1.trans_le h.2.2.2) h.1)

theorem raw_inner :
    inner ℝ (T.sq_int.toLp T.raw) (U.sq_int.toLp U.raw) =
      (∫ x, T.f x * U.f x ∂μ)*(∫ y, T.g y * U.g y ∂ν) := by
  rw [scalar_inner,← integral_prod_mul (fun x => T.f x * U.f x) (fun y => T.g y * U.g y)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp only [raw];ring)

theorem readout {D : X × Y → ℝ} (hd : MemLp D 2 (μ.prod ν)) (A B : ℝ) :
    inner ℝ (hd.toLp D) (T.vector A B) =
      (∫ z, D z * T.raw z ∂μ.prod ν)/Real.sqrt (T.weight A B) := by
  rw [vector,real_inner_smul_right,scalar_inner,div_eq_mul_inv,mul_comm]
end Trial
end V2

#print axioms V2.Trial.weight_pos
#print axioms V2.Trial.raw_inner
#print axioms V2.Trial.readout
end
end RegularityTowerHeight
