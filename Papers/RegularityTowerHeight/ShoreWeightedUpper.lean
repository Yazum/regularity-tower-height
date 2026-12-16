import Papers.RegularityTowerHeight.ChooseSides
import Papers.RegularityTowerHeight.ShoreSetUpper

/- §§1.4, 2.1. Fractional tests and the independent kernel upper bound. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {W : X × Y → ℝ} {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set X} {B : Set Y} {p : Params}

theorem Kernel.fractional (h : Kernel W) (hμ : Divisible μ) (hν : Divisible ν)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ho : OK μ ν W p A B) : fracOK μ ν W p A B := by
  intro f g hf hg hu hv
  let a := (∫ x in A, f x ∂μ) * ∫ y in B, g y ∂ν
  let E := edges μ ν (fun z => W z * (f z.1 * g z.2)) A B
  have ha : 0 ≤ a := mul_nonneg (hf.size μ A).1 (hg.size ν B).1
  have hside (c : ℝ) (hc : c = 1 ∨ c = -1) :
      c * (E/a - density μ ν W A B) ≤ p.ε := by
    obtain ⟨S,hsa,hs,hm,T,htb,ht,hn,he⟩ := h.choose_both hμ hν hA hB hf hg c
    have hh := ho S hsa hs T htb ht (hu.trans_eq hm.symm) (hv.trans_eq hn.symm)
    change |edges μ ν W S T / (μ.real S * ν.real T) - _| ≤ _ at hh
    rw [hm,hn] at hh
    have hd : c * E / a ≤ c * edges μ ν W S T / a := div_le_div_of_nonneg_right he ha
    rw [mul_sub,← mul_div_assoc]
    refine (sub_le_sub hd (le_refl _)).trans ?_
    rw [mul_div_assoc,← mul_sub]
    rcases hc with rfl | rfl
    · rw [one_mul]
      exact (abs_le.mp hh).2
    · rw [neg_one_mul]
      exact neg_le.mpr (abs_le.mp hh).1
  apply abs_le.mpr
  exact ⟨neg_le.mp (by simpa only [neg_one_mul] using hside (-1) (.inr rfl)),
    by simpa only [one_mul] using hside 1 (.inl rfl)⟩

theorem Kernel.frac_weight (h : Kernel W) (hμ : Divisible μ) (hν : Divisible ν)
    {m n : ℕ} (P : Partition X m) (Q : Partition Y n) :
    fracWeight μ ν W p P Q ≤ weight μ ν W p P Q := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · split <;> first | exact le_rfl | exact mul_nonneg measureReal_nonneg measureReal_nonneg
  next hn =>
    rw [if_neg (fun ho => hn (h.fractional hμ hν (P.measurable _) (Q.measurable _) ho))]

instance enlarged_prob (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (enlarged μ) := by unfold enlarged; infer_instance

theorem Kernel.lift_aux (h : Kernel W) : Kernel (ignoreAux W) :=
  ⟨h.meas.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd)), fun _ => h.bounds _⟩

universe i j

theorem kernel_upper (h : p.small 1) : KernelBound.{i,j} p (tower (7 * rounds p)) := by
  intro X Y a b μ ν im iv W hw
  obtain ⟨m,hm,n,hn,P,Q,hq⟩ := set_upper.{i,j} h _ _ (enlarged μ) (enlarged ν)
    _ hw.lift_aux.meas hw.lift_aux.bounds
  exact ⟨m,hm,n,hn,P,Q,
    (hw.lift_aux.frac_weight (aux_divisible μ) (aux_divisible ν) P Q).trans hq⟩

end Shores

#print axioms Shores.Kernel.fractional
#print axioms Shores.Kernel.frac_weight
#print axioms Shores.kernel_upper
end
end RegularityTowerHeight
