import Papers.RegularityTowerHeight.MeasureLag

/- v2 §2.2. Start with trivial partitions, then test (Pⱼ,Qⱼ₊₁) for j = 1,...,t. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m n : ℕ} (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : X × Y → ℝ} (P : Partition X m) (Q : Partition Y n) {ξ : ℝ}
variable {p : Params} {j : ℕ}

theorem refine_cap (h : Kernel W) (hξ : 0 < ξ) (hj : 5 ≤ tower j)
    (hn : n ≤ tower j) (hm : m ≤ tower j) (ht : ⌊1/ξ^2⌋₊ ≤ tower j) :
    ∃ r ≤ tower (j+3), ∃ R : Partition Y r,
      total P Q (blockEnergy μ ν W) ≤ total P R (blockEnergy μ ν W) ∧
      familyCut μ ν W P R ξ := by
  obtain ⟨r,hr,R,_,he,hc⟩ := one_sided μ ν P Q h hξ
  rw [pow_mul] at hr
  exact ⟨r,hr.trans (bit_cost hm hn ht hj),R,he,hc⟩

def Within (μ : Measure X) (ν : Measure Y) (W : X × Y → ℝ) (p : Params) (j : ℕ) :=
  ∃ a ≤ tower j, ∃ b ≤ tower j, ∃ (S : Partition X a) (T : Partition Y b),
    Shores.weight μ ν W p S T ≤ p.b

theorem alternate (h : Kernel W) (hp : 0 < p.lo) (hs : p.hi ≤ 1/10)
    (hj : 5 ≤ tower j) (hm : m ≤ tower j) (hn : n ≤ tower j)
    (ht : ⌊1/(p.lo^6)^2⌋₊ ≤ tower j)
    (hr : familyCut ν μ (fun z => W z.swap) Q P (p.lo^6))
    (t : ℕ) (hb : 1 ≤ total P Q (columnEnergy μ ν W) + (t:ℝ) * increment p)
    (hh : 0 < t ∨ 1 < total P Q (columnEnergy μ ν W)) :
    Within μ ν W p (j + 6*t) := by
  induction t generalizing m n j with
  | zero =>
    exact ((total_bounds P Q μ ν (h.col_bounds μ ν)).2.not_gt
      (hh.resolve_left (Nat.lt_irrefl _))).elim
  | succ t ih =>
    have hξ : 0 < p.lo^6 := by positivity
    obtain ⟨r,hR,R,hmono,hc⟩ := refine_cap μ ν P Q h hξ hj hn hm ht
    rcases le_or_gt (Shores.weight μ ν W p P R) p.b with ha | ha
    · exact ⟨m,hm.trans (tower_mono (by omega)),r,hR.trans (tower_mono (by omega)),P,R,ha⟩
    have hstep := progress μ ν P Q h hp hs R hr hmono hc ha
    have h3 := tower_mono (show j ≤ j+3 by omega)
    have h6 := tower_mono (show j+3 ≤ j+6 by omega)
    obtain ⟨s,hS,S,_,hs'⟩ := refine_cap ν μ R P h.flip hξ (hj.trans h3)
      (hm.trans h3) hR (ht.trans h3)
    have he : total S R (columnEnergy μ ν W) = total P R (columnEnergy μ ν W) :=
      (column_total μ ν S R h).trans (column_total μ ν P R h).symm
    rw [Nat.cast_succ] at hb
    have hb' : 1 < total S R (columnEnergy μ ν W) + (t:ℝ) * increment p := by
      linarith only [hb,hstep,he]
    rw [show j+6*(t+1) = j+6+6*t by omega]
    refine ih S R ((hj.trans h3).trans h6) hS (hR.trans h6) ((ht.trans h3).trans h6)
      hs' hb'.le ?_
    rcases Nat.eq_zero_or_pos t with rfl|ht'
    · right;simpa using hb'
    exact Or.inl ht'

theorem start (h : Kernel W) (hp : 0 < p.lo) (hs : p.hi ≤ 1/10)
    (hj : 5 ≤ tower j) (ht : ⌊1/(p.lo^6)^2⌋₊ ≤ tower j)
    (t : ℕ) (ht' : 0 < t) (hb : 1 ≤ (t:ℝ) * increment p) :
    Within μ ν W p (j + 6 + 6*t) := by
  obtain ⟨S⟩ := Partition.one X
  obtain ⟨T⟩ := Partition.one Y
  have hξ : 0 < p.lo^6 := by positivity
  obtain ⟨r,hR,R,_,_⟩ := refine_cap μ ν S T h hξ hj (by omega) (by omega) ht
  have h3 := tower_mono (show j ≤ j+3 by omega)
  have h6 := tower_mono (show j+3 ≤ j+6 by omega)
  obtain ⟨s,hA,A,_,ha⟩ := refine_cap ν μ R S h.flip hξ (hj.trans h3)
    (by omega) hR (ht.trans h3)
  exact alternate μ ν A R h hp hs ((hj.trans h3).trans h6) hA (hR.trans h6)
    ((ht.trans h3).trans h6) ha t
    (hb.trans (le_add_of_nonneg_left (total_bounds A R μ ν (h.col_bounds μ ν)).1)) (.inl ht')
end Measured
end V2

#print axioms V2.Measured.refine_cap
#print axioms V2.Measured.alternate
#print axioms V2.Measured.start
end
end RegularityTowerHeight
