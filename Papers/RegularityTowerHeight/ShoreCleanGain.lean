import Papers.RegularityTowerHeight.ShoreEnergy

/- §2.1. Linearize the per-row square gain on one chosen bit and integrate
on S. No approximation by finite spaces or pointwise conditional versions. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {W : X × Y → ℝ} (h : Kernel W)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Fintype I]

def changeTerm (ν : Measure Y) (W : X × Y → ℝ) (B T : Set Y) (c : ℝ) (x : X) :=
  2*c*(across ν W T x - across ν W B x / ν.real B * ν.real T) - c^2*ν.real T

include h
theorem Kernel.changed (B T : Set Y) (c : ℝ) : Integrable (changeTerm ν W B T c) μ :=
  (((h.across_int μ ν T).sub (((h.across_int μ ν B).div_const (ν.real B)).mul_const
    (ν.real T))).const_mul (2*c)).sub (integrable_const _)

theorem Kernel.slice_ratio (S : Set X) (B : Set Y) :
    edges μ ν W S B / ν.real B = density μ ν W S B * μ.real S := by
  change edges μ ν W S B / ν.real B =
    edges μ ν W S B / (μ.real S * ν.real B) * μ.real S
  by_cases hz : μ.real S = 0
  · have hb := h.edge_bounds μ ν S B
    have he := le_antisymm (hb.2.trans_eq (by rw [hz,zero_mul])) hb.1
    rw [he,zero_div,zero_div,zero_mul]
  rw [mul_comm (μ.real S),← div_div,div_mul_cancel₀ _ hz]

theorem Kernel.integrate_change (S : Set X) (B T : Set Y) (c : ℝ) :
    (∫ x in S, changeTerm ν W B T c x ∂μ) =
      2*c*(edges μ ν W S T - density μ ν W S B * (μ.real S * ν.real T)) -
        c^2 * (μ.real S * ν.real T) := by
  have hf : Integrable (across ν W T) (μ.restrict S) :=
    (h.across_int μ ν T).integrableOn
  have hg : Integrable (fun x => across ν W B x / ν.real B * ν.real T) (μ.restrict S) :=
    (((h.across_int μ ν B).div_const _).mul_const _).integrableOn
  have hi : Integrable (fun x => 2*c*(across ν W T x - across ν W B x / ν.real B * ν.real T))
      (μ.restrict S) := (hf.sub hg).const_mul _
  unfold changeTerm
  rw [MeasureTheory.integral_sub hi (integrable_const _),integral_const_mul,
    MeasureTheory.integral_sub hf hg,integral_mul_const,integral_div,setIntegral_const,smul_eq_mul,
    ← h.edge_eval,← h.edge_eval,h.slice_ratio]
  ring

theorem Kernel.col_restricted [DecidableEq I] {B : Set Y} {U : I → Set Y} (hs : Split B (atom B U))
    (i : I) (hu : U i ⊆ B) (S : Set X) {e : ℝ} (he : 0 ≤ e)
    (hd : e ≤ |density μ ν W S (U i) - density μ ν W S B|) :
    columnEnergy μ ν W S B + e^2 * (μ.real S * ν.real (U i)) ≤
      ∑ w, columnEnergy μ ν W S (atom B U w) := by
  let c := density μ ν W S (U i) - density μ ν W S B
  have hq := hs.bit i hu
  have hg (x : X) :
      quad (ν.real B) (across ν W B x) + changeTerm ν W B (U i) c x ≤
        ∑ w, quad (ν.real (atom B U w)) (across ν W (atom B U w) x) :=
    quad_gain (w := fun w => ν.real (atom B U w))
      (f := fun w => across ν W (atom B U w) x)
      (fun w => h.across_bounds ν _ x) (h.across_bounds ν B x) (hs.mass ν)
      (h.columns ν hs x) (fun w => w i = true) (hq.mass ν) (h.columns ν hq x) c
  have hb : e^2 * (μ.real S * ν.real (U i)) ≤
      ∫ x in S, changeTerm ν W B (U i) c x ∂μ := by
    rw [h.integrate_change]
    exact gain_sq (h.edge_bounds μ ν S (U i)) he hd
  refine (add_le_add le_rfl hb).trans ?_
  have hi (w) : Integrable (fun x => quad (ν.real (atom B U w)) (across ν W (atom B U w) x))
      (μ.restrict S) := (h.col_int μ ν (atom B U w)).integrableOn
  unfold columnEnergy
  rw [← integral_add (h.col_int μ ν B).integrableOn (h.changed μ ν B (U i) c).integrableOn,
    ← integral_finsetSum univ (fun i _ => hi i)]
  exact integral_mono ((h.col_int μ ν B).add (h.changed μ ν B (U i) c)).integrableOn
    (integrable_finsetSum _ (fun i _ => hi i)) hg

theorem Kernel.col_gain [DecidableEq I] {A S : Set X} {B : Set Y} {U : I → Set Y}
    (hs : Split B (atom B U)) (i : I) (hu : U i ⊆ B) (hS : MeasurableSet S)
    (ha : S ⊆ A) {e : ℝ} (he : 0 ≤ e)
    (hd : e ≤ |density μ ν W S (U i) - density μ ν W S B|) :
    columnEnergy μ ν W A B + e^2 * (μ.real S * ν.real (U i)) ≤
      ∑ w, columnEnergy μ ν W A (atom B U w) := by
  have hx (T : Set Y) : columnEnergy μ ν W (A \ S) T =
      columnEnergy μ ν W A T - columnEnergy μ ν W S T :=
    setIntegral_diff hS (h.col_int μ ν T).integrableOn ha
  have hp := h.col_mono μ ν hs (A \ S)
  simp_rw [hx,sum_sub_distrib] at hp
  linarith only [hp,h.col_restricted μ ν hs i hu S he hd]

end Shores

#print axioms Shores.Kernel.integrate_change
#print axioms Shores.Kernel.col_restricted
#print axioms Shores.Kernel.col_gain
end
end RegularityTowerHeight
