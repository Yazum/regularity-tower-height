import Papers.RegularityTowerHeight.GridAxis
import Papers.RegularityTowerHeight.TestTensor

/- v2 (2.3). Normalized tensors decay in both scale differences on arbitrary product probability spaces. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Real
variable {a b : ℝ} {p q : Index}

theorem gram_overlap (ha : 0 < a) (hb : 0 < b) (T U : Trial μ ν)
    (h : T.fits (dyad a p.1) (dyad b p.2)) (k : U.fits (dyad a q.1) (dyad b q.2)) :
    |inner ℝ (T.vector (dyad a p.1) (dyad b p.2)) (U.vector (dyad a q.1) (dyad b q.2))| ≤
      fade p.1 q.1 * fade p.2 q.2 := by
  let A := T.weight (dyad a p.1) (dyad b p.2)
  let B := U.weight (dyad a q.1) (dyad b q.2)
  have hA : 0 < A := T.weight_pos h
  have hB : 0 < B := U.weight_pos k
  let x := ∫ z, T.f z * U.f z ∂μ
  let y := ∫ z, T.g z * U.g z ∂ν
  have hn : 0 ≤ x := (meet_test T.hf U.hf).1
  have hm : 0 ≤ y := (meet_test T.hg U.hg).1
  have hx : x ≤ min (dyad a p.1) (dyad a q.1) := by
    refine le_min ((meet_test T.hf U.hf).2.trans h.2.1) ?_
    unfold x
    simp_rw [mul_comm (T.f _) (U.f _)]
    exact (meet_test U.hf T.hf).2.trans k.2.1
  have hy : y ≤ min (dyad b p.2) (dyad b q.2) := by
    refine le_min ((meet_test T.hg U.hg).2.trans h.2.2.2) ?_
    unfold y
    simp_rw [mul_comm (T.g _) (U.g _)]
    exact (meet_test U.hg T.hg).2.trans k.2.2.2
  have h₁ : x*y ≤ fade p.1 q.1 ^ 2 * (√A * √B) :=
    axis_bound ha h.2.2.1.le k.2.2.1.le
      (le_add_of_nonneg_right (mul_nonneg (dyad_pos hb _).le h.1.le))
      (le_add_of_nonneg_right (mul_nonneg (dyad_pos hb _).le k.1.le))
      hn hx (meet_sq T.hg U.hg)
  have h₂ : y*x ≤ fade p.2 q.2 ^ 2 * (√A * √B) :=
    axis_bound hb h.1.le k.1.le
      (le_add_of_nonneg_left (mul_nonneg (dyad_pos ha _).le h.2.2.1.le))
      (le_add_of_nonneg_left (mul_nonneg (dyad_pos ha _).le k.2.2.1.le))
      hm hy (meet_sq T.hf U.hf)
  rw [mul_comm y] at h₂
  rw [Trial.vector,Trial.vector,real_inner_smul_left,real_inner_smul_right,Trial.raw_inner]
  change |(√A)⁻¹*((√B)⁻¹*(x*y))| ≤ _
  rw [abs_of_nonneg (by positivity),← mul_assoc,← mul_inv,inv_mul_le_iff₀ (by positivity),mul_comm (√A * √B)]
  exact min_geometric (by positivity) (fade_pos _ _).le (fade_pos _ _).le h₁ h₂
end V2

#print axioms V2.gram_overlap
end
end RegularityTowerHeight
