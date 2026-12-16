import Papers.RegularityTowerHeight.ClassicalV2
import Papers.RegularityTowerHeight.CommonConstruction
import Papers.RegularityTowerHeight.Atomless

/- v2 §1.4. Uniform common-partition bounds with fractional tests, and both original-space versions. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
open scoped unitInterval
universe i j
variable {ε : ℝ}

def UniformCommon {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (W : X × X → ℝ) (ε : ℝ) (m : ℕ) : Prop :=
  ∃ P : Partition X m, (∀ i, μ.real (P.cell i) = 1/m) ∧
    fracWeight μ μ W (equalParams ε) P P ≤ ε

theorem common_weighted (he : 0 < ε) (hsmall : ε ≤ commonRadius) :
    ∃ m : ℕ, 0 < m ∧ (lgStar m : ℝ) ≤ 32 * upperConstant * scale ε ∧
      ∀ (X : Type i) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (W : X × X → ℝ), Kernel W → (∀ z, W z.swap = W z) →
        UniformCommon (enlarged μ) (ignoreAux W) ε m ∧ (Atomless μ → UniformCommon μ W ε m) := by
  have he' := hsmall.trans (min_le_left _ _)
  have he'' := hsmall.trans (min_le_right _ _)
  have hlog : 72 ≤ Real.log (1/ε) := by
    rw [← Real.exp_le_exp,Real.exp_log (by positivity : 0 < 1/ε)]
    rw [le_div_iff₀ he,mul_comm]
    exact (le_div_iff₀ (Real.exp_pos _)).mp he''
  let δ := ε/2
  have hδ : 0 < δ := by unfold δ;positivity
  have hd : δ ≤ ε := by unfold δ;linarith
  have hl := Real.log_le_log (by positivity : 0 < 1/ε) (one_div_le_one_div_of_le hδ hd)
  obtain ⟨j,hj,h5,ht,hh⟩ := common_upper.{0} hδ (hd.trans he') (hlog.trans hl)
  have h1 : δ ≤ 1 := by linarith
  let m := quotaCount (tower j) δ
  obtain ⟨hm,hk,_⟩ := quota_bounds (by omega : 0 < tower j) hδ (le_refl δ)
  have hr : lgStar m ≤ j+11 := (lgStar_le_iff _ _).mpr
    ((quota_ceiling hδ h1 h5 ht).trans (tower_mono (by omega)))
  refine ⟨m,hm,?_,?_⟩
  swap
  ·
    intro X a μ inst W h hs
    rw [show ε = 2*δ by unfold δ;ring]
    exact ⟨common_construction (aux_divisible μ) h.lift_aux (fun z => hs (z.1.1,z.2.1)) hδ h1 hm hk hj,
      fun ha => common_construction (divisible ha) h hs hδ h1 hm hk hj⟩
  have hs : Real.sqrt ε ≤ 2*Real.sqrt δ := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt hδ.le]
    exact ⟨by positivity,by unfold δ;linarith⟩
  have ha : ε^4 * Real.sqrt ε ≤ 32 * (δ^4 * Real.sqrt δ) := by
    refine (mul_le_mul_of_nonneg_left hs (pow_nonneg he.le 4)).trans_eq ?_
    unfold δ
    ring
  have hp : 0 < Real.log (1/ε) := by linarith
  rw [scale_identity he,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have hh' := mul_le_mul ha hl hp.le (by positivity)
  have hh'' := mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr hr) hh' (by positivity) (by positivity)
  linarith only [hh'',hh]

def OriginalBound (p : Params) (M : ℕ) : Prop :=
  ∀ (X : Type i) (Y : Type j) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W : X × Y → ℝ), Atomless μ → Atomless ν → Kernel W →
      ∃ m ≤ M, ∃ n ≤ M, ∃ (P : Partition X m) (Q : Partition Y n),
        fracWeight μ ν W p P Q ≤ p.b

theorem independent_atomless : UpperBound OriginalBound.{i,j} := by
  apply upper_of_tower
  intro p h
  have hp := h.mono (by norm_num : (1:ℝ)/1000 ≤ 1)
  refine ⟨7 * rounds p,?_,?_⟩
  · intro X Y a b μ ν im iv W hμ hν hw
    obtain ⟨m,hm,n,hn,P,Q,hq⟩ := set_upper.{i,j} hp (by linarith only [h.2.1]) _ _ μ ν
      _ hw.meas hw.bounds
    exact ⟨m,hm,n,hn,P,Q,
      (hw.frac_weight (divisible hμ) (divisible hν) P Q).trans hq⟩
  push_cast
  linarith only [(round_bounds hp).2,(rate_bounds hp).1]
end Measured
end V2

#print axioms V2.Measured.common_weighted
#print axioms V2.Measured.independent_atomless
end
end RegularityTowerHeight
