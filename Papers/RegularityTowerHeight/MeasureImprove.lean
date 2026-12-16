import Papers.RegularityTowerHeight.MeasureProbe
import Papers.RegularityTowerHeight.MeasureRefines

/- v2 Lemma 2.1. Increase only column energy, by the squared sum of errors. No atomlessness. -/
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

theorem improve (h : Kernel W) (hξ : 0 < ξ) (hf : ¬ familyCut μ ν W P Q ξ) :
    ∃ R : Partition Y (n*2^m), Refines R Q ∧
      total P Q (blockEnergy μ ν W) ≤ total P R (blockEnergy μ ν W) ∧
      total P Q (columnEnergy μ ν W) + ξ^2 < total P R (columnEnergy μ ν W) := by
  obtain ⟨F,ht⟩ := not_forall.mp hf
  let U := fun j i => (F j i).T
  have hm (j i) : MeasurableSet (U j i) := (F j i).tm
  obtain ⟨R,hr⟩ := Q.cut hm
  have hs j := atom_split (Q.measurable j) (hm j)
  refine ⟨R,atoms_refine Q R hr,?_,?_⟩
  · rw [total_swap P R,total_swap P Q]
    exact total_rows Q P R hr _ _ (fun j i => h.columns_mono μ ν (hs j) (P.cell i))
  let G := fun j i => columnEnergy μ ν W (P.cell i) (Q.cell j) +
    (F j i).shift μ ν W ^ 2 * (F j i).area μ ν
  rw [total_swap P R,total_swap P Q]
  refine lt_of_lt_of_le ?_ (total_rows Q P R hr _ G ?_)
  · unfold G total
    simp only [sum_add_distrib]
    exact add_lt_add_right ((pow_lt_pow_left₀ (lt_of_not_ge ht) hξ.le (by decide : (2:ℕ) ≠ 0)).trans_le
      (family_square μ ν P Q W F)) _
  · intro j i
    exact h.col_gain μ ν (hs j) i (F j i).right (F j i).sm
      (F j i).left (abs_nonneg _) le_rfl

theorem iterate (h : Kernel W) (hξ : 0 < ξ) (N : ℕ)
    (hn : 1 < total P Q (columnEnergy μ ν W) + ((N:ℝ)+1)*ξ^2) :
    ∃ k ≤ n*(2^m)^N, ∃ R : Partition Y k, Refines R Q ∧
      total P Q (blockEnergy μ ν W) ≤ total P R (blockEnergy μ ν W) ∧
      familyCut μ ν W P R ξ := by
  induction N generalizing n with
  | zero =>
    refine ⟨n,by simp,Q,fun j => ⟨j,Set.Subset.rfl⟩,le_rfl,?_⟩
    by_contra hf
    obtain ⟨R,_,_,hg⟩ := improve μ ν P Q h hξ hf
    have hu := (total_bounds P R μ ν (h.col_bounds μ ν)).2
    norm_num at hn
    linarith only [hn,hg,hu]
  | succ N ih =>
    by_cases hc : familyCut μ ν W P Q ξ
    · exact ⟨n,Nat.le_mul_of_pos_right _ (by positivity),Q,
        fun j => ⟨j,Set.Subset.rfl⟩,le_rfl,hc⟩
    obtain ⟨R,hr,he,hg⟩ := improve μ ν P Q h hξ hc
    rw [Nat.cast_succ] at hn
    obtain ⟨k,hk,T,ht,ha,hb⟩ := ih R (by linarith only [hn,hg])
    rw [pow_succ',← mul_assoc]
    exact ⟨k,hk,T,ht.trans hr,he.trans ha,hb⟩

theorem one_sided (h : Kernel W) (hξ : 0 < ξ) :
    ∃ k ≤ n*2^(m*⌊1/ξ^2⌋₊), ∃ R : Partition Y k, Refines R Q ∧
      total P Q (blockEnergy μ ν W) ≤ total P R (blockEnergy μ ν W) ∧
      familyCut μ ν W P R ξ := by
  rw [pow_mul]
  refine iterate μ ν P Q h hξ _ ?_
  have hp := (total_bounds P Q μ ν (h.col_bounds μ ν)).1
  exact lt_of_lt_of_le ((div_lt_iff₀ (by positivity : 0 < ξ^2)).mp
    (Nat.lt_floor_add_one (1/ξ^2))) (le_add_of_nonneg_left hp)
end Measured
end V2

#print axioms V2.Measured.improve
#print axioms V2.Measured.iterate
#print axioms V2.Measured.one_sided
end
end RegularityTowerHeight
