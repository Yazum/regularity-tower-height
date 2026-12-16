import Papers.RegularityTowerHeight.ShoreRow

/- §2.1. Column-only cleaning while the row partition stays fixed. Bound
the full sequence of cuts by one exponential with a polynomial coefficient. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m n : ℕ} (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {W : X × Y → ℝ} (p : Params) (P : Partition X m) (Q : Partition Y n)

theorem col_cost (h : Kernel W) (hu : 0 < p.u) (hv : 0 < p.v) (he : 0 < p.ε)
    (hbad : p.b/2 < colBad μ ν W p P Q) :
    ∃ R : Partition Y (n*2^m),
      total P Q (blockEnergy μ ν W) ≤ total P R (blockEnergy μ ν W) ∧
      total P Q (columnEnergy μ ν W) + colRate p ≤ total P R (columnEnergy μ ν W) := by
  let F := colFail μ ν W p
  let E := columnEnergy μ ν W
  let g := penalty μ ν F
  let k := (p.ε/2)^2 * (p.u*p.v)
  have wit (j : Fin n) (i : Fin m) : ∃ T ⊆ Q.cell j, MeasurableSet T ∧
      (F (P.cell i) (Q.cell j) → ∃ S ⊆ P.cell i, MeasurableSet S ∧
        p.u * μ.real (P.cell i) ≤ μ.real S ∧ p.v * ν.real (Q.cell j) ≤ ν.real T ∧
        p.ε/2 < |density μ ν W S T - density μ ν W S (Q.cell j)|) := by
    by_cases hf : F (P.cell i) (Q.cell j)
    · obtain ⟨S,hs,hS,T,ht,hT,ha,hb,hc⟩ := hf
      exact ⟨T,ht,hT,fun _ => ⟨S,hs,hS,ha,hb,hc⟩⟩
    · exact ⟨∅,Set.empty_subset _,MeasurableSet.empty,fun ht => (hf ht).elim⟩
  choose U hU hm ht using wit
  obtain ⟨R,hr⟩ := Q.cut hm
  have hs j := atom_split (Q.measurable j) (hm j)
  refine ⟨R,?_,?_⟩
  · rw [total_swap P R,total_swap P Q]
    exact total_rows Q P R hr _ _ (fun j i => h.columns_mono μ ν (hs j) (P.cell i))
  let G := fun j i => E (P.cell i) (Q.cell j) + k*g (P.cell i) (Q.cell j)
  rw [total_swap P R]
  refine le_trans ?_ (total_rows Q P R hr _ G ?_)
  · rw [sum_comm]
    unfold G
    simp only [sum_add_distrib,← mul_sum]
    have hh : colRate p ≤ k * colBad μ ν W p P Q :=
      le_trans (le_of_eq (by unfold colRate k;ring) : colRate p ≤ k*(p.b/2))
        (mul_le_mul_of_nonneg_left hbad.le (by unfold k;positivity))
    exact add_le_add le_rfl hh
  intro j i
  unfold G g penalty
  split
  · rename_i hf
    obtain ⟨S,ha,hS,hb,hc,hd⟩ := ht j i hf
    refine le_trans ?_ (h.col_gain μ ν (hs j) i (hU j i) hS ha
      (by positivity : 0 ≤ p.ε/2) hd.le)
    have hmul := mul_le_mul hb hc (mul_nonneg hv.le measureReal_nonneg) measureReal_nonneg
    exact add_le_add le_rfl (le_trans (le_of_eq (by unfold k;ring) :
      k * (μ.real (P.cell i)*ν.real (Q.cell j)) ≤
        (p.ε/2)^2 * (p.u * μ.real (P.cell i) * (p.v*ν.real (Q.cell j))))
      (mul_le_mul_of_nonneg_left hmul (sq_nonneg _)))
  · rw [mul_zero,add_zero]
    exact h.col_mono μ ν (hs j) _

theorem clean_columns (h : Kernel W) (hu : 0 < p.u) (hv : 0 < p.v) (he : 0 < p.ε)
    (N : ℕ) (hn : 1 < total P Q (columnEnergy μ ν W) + N * colRate p) :
    ∃ k ≤ n*(2^m)^N, ∃ R : Partition Y k,
      total P Q (blockEnergy μ ν W) ≤ total P R (blockEnergy μ ν W) ∧
      colBad μ ν W p P R ≤ p.b/2 := by
  induction N generalizing n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero] at hn
    exact ((total_bounds P Q μ ν (h.col_bounds μ ν)).2.not_gt hn).elim
  | succ N ih =>
    rcases le_or_gt (colBad μ ν W p P Q) (p.b/2) with ha | ha
    · exact ⟨n,Nat.le_mul_of_pos_right _ (by positivity),Q,le_rfl,ha⟩
    obtain ⟨Q',hg,hgain⟩ := col_cost μ ν p P Q h hu hv he ha
    rw [Nat.cast_succ] at hn
    obtain ⟨k,hk,R,hr,hc⟩ := ih Q' (by linarith only [hn,hgain])
    rw [pow_succ',← mul_assoc]
    exact ⟨k,hk,R,hg.trans hr,hc⟩

end Shores

#print axioms Shores.col_cost
#print axioms Shores.clean_columns
end
end RegularityTowerHeight
