import Papers.RegularityTowerHeight.ShoreColumn
import Papers.RegularityTowerHeight.TowerCost

/- §2.1. After column cleaning, a remaining failure forces a row cut.
Only the number of row cuts contributes at leading order to the height. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores

theorem bit_cost {m n r h : ℕ} (hm : m ≤ tower h) (hn : n ≤ tower h)
    (hr : r ≤ tower h) (hh : 5 ≤ tower h) :
    n*(2^m)^r ≤ tower (h+3) := by
  have ht := bound_algebra (le_refl (tower h)) (by omega : 1 ≤ tower h) hr hh
  rw [one_pow,mul_one] at ht
  have hb : 2^m ≤ factor (tower h) := (Nat.pow_le_pow_right (by decide) hm).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  exact (Nat.mul_le_mul hn (Nat.pow_le_pow_left hb _)).trans ht

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {W : X × Y → ℝ} {p : Params} {m n r h : ℕ}

theorem outer (hw : Kernel W) (hu : 0 < p.u) (hv : 0 < p.v) (he : 0 < p.ε)
    (hr : 1 < r * colRate p) (P : Partition X m) (Q : Partition Y n)
    (hh : 5 ≤ tower h) (hr' : r ≤ tower h) (hm : m ≤ tower h) (hn : n ≤ tower h)
    (t : ℕ) (ht : 1 < total P Q (blockEnergy μ ν W) + t * rowRate p) :
    ∃ a ≤ tower (h+6*t), ∃ b ≤ tower (h+6*t),
      ∃ (S : Partition X a) (T : Partition Y b), weight μ ν W p S T ≤ p.b := by
  induction t generalizing h m n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero] at ht
    exact ((total_bounds P Q μ ν (hw.block_bounds μ ν)).2.not_gt ht).elim
  | succ t ih =>
    have h0 := (total_bounds P Q μ ν (hw.col_bounds μ ν)).1
    obtain ⟨k,hk,R,hE,hb⟩ := clean_columns μ ν p P Q hw hu hv he r (by linarith only [hr,h0])
    have hsize := hk.trans (bit_cost hm hn hr' hh)
    rcases le_or_gt (weight μ ν W p P R) p.b with ha | ha
    · exact ⟨m,hm.trans (tower_mono (by omega)),k,hsize.trans (tower_mono (by omega)),P,R,ha⟩
    have hbad : p.b/2 < rowBad μ ν W p P R := by
      linarith only [ha,hb,bad_split μ ν W p P R]
    obtain ⟨S,hS⟩ := row_cost μ ν p P R hw hu he hbad
    have hm' := tower_mono (show h ≤ h+3 by omega)
    have h3 := hh.trans hm'
    have hpay := bit_cost hsize (hm.trans hm') (by omega : 1 ≤ tower (h+3)) h3
    rw [pow_one] at hpay
    have h6 := tower_mono (show h+3 ≤ h+6 by omega)
    rw [Nat.cast_succ] at ht
    rw [show h+6*(t+1) = h+6+6*t by omega]
    exact ih S R (h3.trans h6) ((hr'.trans hm').trans h6)
      hpay (hsize.trans h6) (by linarith only [ht,hE,hS])

theorem upper_rows (hw : Kernel W) (hu : 0 < p.u) (hv : 0 < p.v) (he : 0 < p.ε)
    (hr : 1 < r * colRate p) (hh : 5 ≤ tower h) (hr' : r ≤ tower h)
    (t : ℕ) (ht : 1 < t * rowRate p) :
    ∃ a ≤ tower (h+6*t), ∃ b ≤ tower (h+6*t),
      ∃ (S : Partition X a) (T : Partition Y b), weight μ ν W p S T ≤ p.b := by
  obtain ⟨P⟩ := Partition.one X
  obtain ⟨Q⟩ := Partition.one Y
  exact outer μ ν hw hu hv he hr P Q hh hr' (by omega) (by omega) t
    (ht.trans_le (le_add_of_nonneg_left (total_bounds P Q μ ν (hw.block_bounds μ ν)).1))

def Params.swap (p : Params) : Params := ⟨p.v,p.u,p.b,p.ε⟩

theorem density_swap (W : X × Y → ℝ) (A : Set X) (B : Set Y) :
    density ν μ (fun z => W z.swap) B A = density μ ν W A B := by
  change edges ν μ _ B A / _ = edges μ ν _ A B / _
  rw [edge_flip,mul_comm]

theorem ok_swap (p : Params) (W : X × Y → ℝ) (A : Set X) (B : Set Y) :
    OK ν μ (fun z => W z.swap) p.swap B A ↔ OK μ ν W p A B := by
  unfold OK
  simp_rw [density_swap]
  exact ⟨fun h S hS hs T hT ht hu hv => h T hT ht S hS hs hv hu,
    fun h T hT ht S hS hs hv hu => h S hS hs T hT ht hu hv⟩

theorem weight_swap (p : Params) (W : X × Y → ℝ) (P : Partition X m) (Q : Partition Y n) :
    weight ν μ (fun z => W z.swap) p.swap Q P = weight μ ν W p P Q := by
  unfold weight
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [ok_swap,mul_comm]

end Shores

#print axioms Shores.bit_cost
#print axioms Shores.outer
#print axioms Shores.upper_rows
#print axioms Shores.weight_swap
end
end RegularityTowerHeight
