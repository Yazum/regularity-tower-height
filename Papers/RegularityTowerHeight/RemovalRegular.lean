import Papers.RegularityTowerHeight.Sections
import Papers.RegularityTowerHeight.IndicatorTest
import Papers.RegularityTowerHeight.Removal
import Papers.RegularityTowerHeight.ModelRegular

/- v2 §5.1. Transfer every regular parent pair from the enlarged kernel, retaining both testing thresholds. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
open scoped unitInterval
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W V : X × Y → ℝ} {ξ : ℝ}
variable {L N : Type*} [Fintype L] [Fintype N] {m k l n : ℕ} {p : Params} {δ : ℝ}
    {π : X → L} {obs : Y → N} {D : L × N → ℝ}
    {P : Partition (X × I) l} {Q : Partition (Y × I) n}

def relaxed (p : Params) : Params := ⟨p.u,p.v,2*p.b,2*p.ε⟩

theorem removal_ok (hm : 0 < m) (hδ : 0 < δ) (hl : δ ≤ 1)
    (hu : δ ≤ p.u) (hv : δ ≤ p.v) (he : δ ≤ p.ε)
    (h : Kernel W) (hπ : Visible π) (hobs : Visible obs) (hd : Bounded D)
    (hc : Close μ ν W (pull D π obs) (cutSize m δ))
    (E : Removal μ π P m) (F : Removal ν obs Q m)
    (s : Pure m (sizes μ P)) (t : Pure m (sizes ν Q))
    (hr : fracOK (enlarged μ) (enlarged ν) (ignoreAux W) p (P.cell s.1) (Q.cell t.1)) :
    OK μ ν W (relaxed p) {x | E.labels.key x = .inl s} {y | F.labels.key y = .inl t} := by
  have ht : Kernel (pull D π obs) := ⟨((hπ.pair hobs).test hd).1,fun _ => hd _⟩
  have hg : Kernel (pull D (observe π) (observe obs)) := ht.lift_aux
  have ha : Close (enlarged μ) (enlarged ν) (pull D (observe π) (observe obs))
      (ignoreAux W) (cutSize m δ) := by
    intro A B hA hB
    rw [abs_sub_comm]
    exact hc.aux h ht A B hA hB
  let q : Params := ⟨p.u,p.v,p.b,p.ε + δ/50⟩
  have hg' := close_regular hm hδ hl ha (P.measurable _) (Q.measurable _)
    (parent_size hm s) (parent_size hm t) hu hv (ordinary hr) (q := q) le_rfl le_rfl le_rfl
  have hf := hg.fractional (aux_divisible μ) (aux_divisible ν)
    (P.measurable _) (Q.measurable _) hg'
  have hm' : 0 < 1/(m:ℝ) := by positivity
  have ht' := ticket_regular (visible_observe hπ) (visible_observe hobs)
    (P.measurable _) (Q.measurable _) hd (p := q) (hδ.trans_le hu) (hδ.trans_le hv)
    (mul_pos (hm'.trans_le (parent_size hm s)) (hm'.trans_le (parent_size hm t))) hf
  have hs := E.exactLaw s
  have ht'' := F.exactLaw t
  have hres := model_regular hm hπ hobs hd hs ht'' (hδ.trans_le hu) (hδ.trans_le hv) ht' p.b
  exact close_regular (p := q) hm hδ hl hc hs.1 ht''.1 hs.2.1.ge ht''.2.1.ge hu hv hres le_rfl le_rfl
    (show p.ε + δ/50 + δ/50 ≤ 2*p.ε by linarith only [hδ,he])
end Measured
end V2

#print axioms V2.Measured.removal_ok
end
end RegularityTowerHeight
