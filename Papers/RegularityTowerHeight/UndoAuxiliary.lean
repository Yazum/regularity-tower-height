import Papers.RegularityTowerHeight.RemovalCost
import Papers.RegularityTowerHeight.CommonApprox

/- v2 §5.1. Remove given auxiliary partitions on atomless spaces. For a common partition perform the allocation once. -/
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
variable {m k n l : ℕ} {p : Params} {δ : ℝ}

theorem undo_both (hm : 0 < m) (hδ : 0 < δ) (hl : δ ≤ 1)
    (hu : δ ≤ p.u) (hv : δ ≤ p.v) (he : δ ≤ p.ε)
    (hμ : Atomless μ) (hν : Atomless ν) (h : Kernel W)
    (hk : 10 * (k:ℝ) ≤ p.b * m) (hi : l ≤ k) (hj : n ≤ k)
    (P : Partition (X × I) l) (Q : Partition (Y × I) n)
    (hcost : fracWeight (enlarged μ) (enlarged ν) (ignoreAux W) p P Q ≤ p.b) :
    ∃ (E : Partition X m) (F : Partition Y m), (∀ i, μ.real (E.cell i) = 1/m) ∧
      (∀ j, ν.real (F.cell j) = 1/m) ∧ fracWeight μ ν W (relaxed p) E F ≤ 2*p.b := by
  let ξ := cutSize m δ
  have hξ : 0 < ξ := by unfold ξ cutSize; positivity
  let t := min (ξ/4) commonThreshold
  have ht : 0 < t := lt_min (by positivity) commonThreshold_pos
  have ht' := diagonal_small ht (min_le_right _ _)
  obtain ⟨a,_,b,_,U,V,hb⟩ := set_upper (ht'.mono (by norm_num))
    (ht'.2.1.trans (by norm_num)) X Y μ ν W h.meas h.bounds
  obtain ⟨f,g,D,hf,hg,hd,hc⟩ := close_partition ht h U V hb
  have hc' : Close μ ν W (pull D f g) ξ :=
    fun A B hA hB => (hc A B hA hB).trans (by linarith only [hξ,show t ≤ ξ/4 from min_le_left _ _])
  obtain ⟨E⟩ := remove_aux hμ hf hm P
  obtain ⟨F⟩ := remove_aux hν hg hm Q
  exact ⟨E.cells,F.cells,E.mass,F.mass,
    removal_weight hm hδ hl hu hv he hμ hν h hf hg hd hc' E F hk hi hj hcost⟩

theorem undo_common {U : X × X → ℝ} (hm : 0 < m) (hδ : 0 < δ) (hl : δ ≤ 1)
    (hu : δ ≤ p.u) (hv : δ ≤ p.v) (he : δ ≤ p.ε)
    (hμ : Atomless μ) (h : Kernel U) (hs : ∀ z, U z.swap = U z)
    (hk : 10 * (k:ℝ) ≤ p.b * m) (hi : l ≤ k) (P : Partition (X × I) l)
    (hcost : fracWeight (enlarged μ) (enlarged μ) (ignoreAux U) p P P ≤ p.b) :
    ∃ E : Partition X m, (∀ i, μ.real (E.cell i) = 1/m) ∧
      fracWeight μ μ U (relaxed p) E E ≤ 2*p.b := by
  have hξ : 0 < cutSize m δ := by unfold cutSize; positivity
  obtain ⟨N,hN,f,D,hf,_,hd,_,hc⟩ := approximate_common (divisible hμ) h hs hξ
  obtain ⟨E⟩ := remove_aux hμ hf hm P
  exact ⟨E.cells,E.mass,removal_weight hm hδ hl hu hv he hμ hμ h hf hf hd hc E E hk hi hi hcost⟩
end Measured
end V2

#print axioms V2.Measured.undo_both
#print axioms V2.Measured.undo_common
end
end RegularityTowerHeight
