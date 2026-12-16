import Papers.RegularityTowerHeight.SmallPieces

/- v2 §§1.4, 5.1. Every atomless finite measure splits at each prescribed real mass. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {A : Set X} {r : ℝ}

theorem union_bound (C : ℕ → Choices μ A r) (hc : ∀ n, (C n).val ⊆ (C (n+1)).val) :
    μ.real (⋃ n, (C n).val) ≤ r := by
  have h : Monotone (fun n => (C n).val) := monotone_nat_of_le_succ hc
  have ht : μ (⋃ n, (C n).val) ≤ ENNReal.ofReal r := by
    rw [h.measure_iUnion]
    refine iSup_le fun n => ?_
    rw [← ofReal_measureReal (μ := μ) (s := (C n).val)]
    exact ENNReal.ofReal_le_ofReal (C n).property.2.2
  have hr := (measureReal_nonneg (μ := μ)).trans (C 0).property.2.2
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq (ENNReal.toReal_ofReal hr)

theorem divisible (h : Atomless μ) : Divisible μ := by
  intro A hA r hr hmax
  choose next hn he using fun S : Choices μ A r => extend S
  let init : Choices μ A r := ⟨∅,Set.empty_subset _,MeasurableSet.empty,by simpa using hr⟩
  let C : ℕ → Choices μ A r := Nat.rec init (fun _ S => next S)
  have hc (n : ℕ) : (C n).val ⊆ (C (n+1)).val := hn _
  let B := ⋃ n, (C n).val
  have hb : B ⊆ A := Set.iUnion_subset fun n => (C n).property.1
  have hm : MeasurableSet B := MeasurableSet.iUnion fun n => (C n).property.2.1
  have hu : μ.real B ≤ r := union_bound C hc
  refine ⟨B,hb,hm,hu.antisymm ?_⟩
  by_contra! hl
  obtain ⟨S,hs,hS,hp,hq⟩ := tiny_subset h (hA.diff hm)
    (by rw [measureReal_diff hb hm];linarith) (sub_pos.mpr hl)
  have gain (i : ℕ) : μ.real S ≤ 2 * (μ.real (C (i+1)).val - μ.real (C i).val) := by
    have hi : (C i).val ⊆ B := Set.subset_iUnion (fun n => (C n).val) i
    have hd : Disjoint (C i).val S := Set.disjoint_left.mpr fun _ hx hy => (hs hy).2 (hi hx)
    have hsum := measureReal_union hd hS (μ := μ)
    have hle : μ.real ((C i).val ∪ S) ≤ r := by
      linarith only [hsum,hq,measureReal_mono hi (μ := μ)]
    let U : Choices μ A r := ⟨(C i).val ∪ S,
      Set.union_subset (C i).property.1 (hs.trans Set.diff_subset),
      (C i).property.2.1.union hS,hle⟩
    have hs' := he (C i) U Set.subset_union_left
    change μ.real ((C i).val ∪ S) - _ ≤ 2 * (μ.real (C (i+1)).val - _) at hs'
    linarith only [hs',hsum]
  obtain ⟨n,ht⟩ := exists_nat_gt (2*r / μ.real S)
  have hsum := sum_le_sum (s := range n) fun i _ => gain i
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,
    sum_range_sub (fun i => μ.real (C i).val)] at hsum
  linarith only [hsum,(div_lt_iff₀ hp).mp ht,(C n).property.2.2,
    show 0 ≤ μ.real (C 0).val from measureReal_nonneg]
end Measured
end V2

#print axioms V2.Measured.union_bound
#print axioms V2.Measured.divisible
end
end RegularityTowerHeight
