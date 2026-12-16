import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Papers.RegularityTowerHeight.FiniteEvents

/- v2 §3.2, (3.2). Hoeffding's lemma in the finite law notation. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open ProbabilityTheory Real
open MeasureTheory (Measure)
variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}

theorem finite_hoeffding (hp : Law p) (f : Ω → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x y, f x - f y ≤ c) (t : ℝ) :
    volume p (fun x => exp (t*(f x - volume p f))) ≤ exp (c^2*t^2/8) := by
  letI : MeasurableSpace Ω := ⊤
  letI : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  have hs : ∑ x, ENNReal.ofReal (p x) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.pos i),hp.total,ENNReal.ofReal_one]
  let q := PMF.ofFintype (fun x => ENNReal.ofReal (p x)) hs
  have hv (g : Ω → ℝ) : (∫ x, g x ∂q.toMeasure) = volume p g := by
    rw [PMF.integral_eq_sum]
    exact sum_congr rfl fun x _ => by
      change (ENNReal.ofReal (p x)).toReal * g x = p x * g x
      rw [ENNReal.toReal_ofReal (hp.pos x)]
  have hn : (univ : Finset Ω).Nonempty := by
    by_contra h
    have h0 := hp.total
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at h0
    norm_num at h0
  obtain ⟨m,_,hm⟩ := exists_min_image univ f hn
  have h : ∀ᵐ x ∂q.toMeasure, f x ∈ Set.Icc (f m) (f m+c) :=
    Filter.Eventually.of_forall fun x => ⟨hm x (mem_univ x),by linarith only [hf x m]⟩
  have hg := (hasSubgaussianMGF_of_mem_Icc
    (measurable_of_finite f).aemeasurable h).mgf_le t
  rw [mgf,hv,hv] at hg
  refine hg.trans_eq (congrArg exp ?_)
  simp only [add_sub_cancel_left,NNReal.coe_pow,NNReal.coe_div,NNReal.coe_ofNat,
    coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hc]
  ring
end V2

#print axioms V2.finite_hoeffding
end
end RegularityTowerHeight
