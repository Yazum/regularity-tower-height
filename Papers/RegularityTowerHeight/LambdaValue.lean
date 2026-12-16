import Papers.RegularityTowerHeight.TestTensor

/- v2 (2.3). Take the supremum of the squared quotient, including all positive test masses. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def testValues (μ : Measure X) (ν : Measure Y) (D : X × Y → ℝ) (A B : ℝ) : Set ℝ :=
  {z | ∃ T : Trial μ ν, T.fits A B ∧
    z = ((∫ p, D p * T.raw p ∂μ.prod ν) / Real.sqrt (T.weight A B))^2}

def lambdaSq (μ : Measure X) (ν : Measure Y) (D : X × Y → ℝ) (A B : ℝ) :=
  sSup (testValues μ ν D A B)

theorem values_nonempty (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (D : X × Y → ℝ) {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    (testValues μ ν D A B).Nonempty := by
  have hc (a : ℝ) (h : 0 < a) : 0 < min a 1 ∧ min a 1 ≤ 1 := ⟨lt_min h one_pos,min_le_right _ _⟩
  let T : Trial μ ν := ⟨fun _ => min A 1,fun _ => min B 1,
    ⟨measurable_const,fun _ => ⟨(hc A ha).1.le,(hc A ha).2⟩⟩,
    measurable_const,fun _ => ⟨(hc B hb).1.le,(hc B hb).2⟩⟩
  refine ⟨_,T,?_,rfl⟩
  simp [Trial.fits,Trial.left,Trial.right,T,ha,hb]
end V2

#print axioms V2.values_nonempty
end
end RegularityTowerHeight
