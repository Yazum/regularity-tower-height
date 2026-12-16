import Papers.RegularityTowerHeight.Pairing
import Papers.RegularityTowerHeight.CyclicExposure

/- v2 Lemma 2.2. At every active position cancel the selected levels against the two mass caps. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {D : X × Y → ℝ} {δ : ℝ} {L : ℕ} [NeZero L]

def ceilingAt (δ : ℝ) (w : Draws L) := dyad δ w.1.val

theorem cap_exact (w : Draws L) (i : Fin L) (h : cyclic w i ≠ 0) (δ : ℝ) :
    cyclic w i * ceilingAt δ w = δ := by
  rw [(cyclic_values w i).resolve_left h,ceilingAt,dyad,zpow_natCast]
  field_simp

theorem weighted_pairing (hd : MemLp D 2 (μ.prod ν)) (hδ : 0 < δ)
    (w z : Draws L) (i : Fin L) (T : Trial μ ν)
    (hf : cyclic w i * T.left ≤ δ) (hg : cyclic z i * T.right ≤ δ) :
    (cyclic w i * cyclic z i * |T.pairing D|)^2 ≤
      (cyclic w i * T.left + cyclic z i * T.right) *
      (δ * (cyclic w i * cyclic z i * lambdaSq μ ν D (ceilingAt δ w) (ceilingAt δ z))) := by
  by_cases hw : cyclic w i = 0
  · simp [hw]
  by_cases hz : cyclic z i = 0
  · simp [hz]
  have hx := lt_of_le_of_ne ((cyclic_law w).pos i) (Ne.symm hw)
  have hy := lt_of_le_of_ne ((cyclic_law z).pos i) (Ne.symm hz)
  have hp := cap_exact w i hw δ
  have hq := cap_exact z i hz δ
  have ha : 0 < ceilingAt δ w := dyad_pos hδ _
  have hb : 0 < ceilingAt δ z := dyad_pos hδ _
  have hh := T.paired_bound hd ha hb (le_of_mul_le_mul_left (hf.trans_eq hp.symm) hx)
    (le_of_mul_le_mul_left (hg.trans_eq hq.symm) hy)
  rw [mul_pow,sq_abs]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_
  have he : cyclic w i * cyclic z i * T.weight (ceilingAt δ w) (ceilingAt δ z) =
      δ*(cyclic w i * T.left + cyclic z i * T.right) := by
    calc
      _ = (cyclic w i * ceilingAt δ w)*(cyclic z i*T.right) +
          (cyclic z i * ceilingAt δ z)*(cyclic w i*T.left) := by unfold Trial.weight;ring
      _ = _ := by rw [hp,hq];ring
  rw [sq,mul_assoc (cyclic w i * cyclic z i) (cyclic w i * cyclic z i),
    ← mul_assoc (cyclic w i * cyclic z i) (T.weight _ _),he]
  ring
end V2

#print axioms V2.cap_exact
#print axioms V2.weighted_pairing
end
end RegularityTowerHeight
