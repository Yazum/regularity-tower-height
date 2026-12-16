import Papers.RegularityTowerHeight.CyclicMixture
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/- v2 §§2.3–2.4. Interpret the conditional laws at each hidden level as probability measures. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory
variable {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] {p : X → ℝ} {q : Y → ℝ}

def discrete (hp : Law p) : PMF X :=
  PMF.ofFintype (fun x => ENNReal.ofReal (p x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.pos i),hp.total,ENNReal.ofReal_one])

theorem discrete_int (hp : Law p) (f : X → ℝ) :
    (∫ x, f x ∂(discrete hp).toMeasure) = volume p f := by
  rw [PMF.integral_eq_sum]
  exact sum_congr rfl fun x _ => by
    change (ENNReal.ofReal (p x)).toReal * f x = p x * f x
    rw [ENNReal.toReal_ofReal (hp.pos x)]

theorem discrete_L2 (μ : Measure X) [IsFiniteMeasure μ] (D : X → ℝ) : MemLp D 2 μ :=
  ⟨(measurable_of_finite D).aestronglyMeasurable,eLpNorm_lt_top_of_finite⟩

theorem discrete_prod (hp : Law p) (hq : Law q) (D : X × Y → ℝ) :
    (∫ z, D z ∂(discrete hp).toMeasure.prod (discrete hq).toMeasure) = volume (tensor p q) D := by
  rw [integral_prod D ((discrete_L2 _ D).integrable (by norm_num)),vol_product]
  simp_rw [discrete_int]

theorem discrete_square (hp : Law p) (hq : Law q) (D : X × Y → ℝ) :
    (∫ z, D z ^ 2 ∂(discrete hp).toMeasure.prod (discrete hq).toMeasure) =
      dot (tensor p q) D D := by
  simp only [discrete_prod,sq]
  rfl
end V2

#print axioms V2.discrete_int
#print axioms V2.discrete_L2
#print axioms V2.discrete_prod
#print axioms V2.discrete_square
end
end RegularityTowerHeight
