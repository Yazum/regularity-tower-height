import Papers.RegularityTowerHeight.ShoreCut
import Papers.RegularityTowerHeight.ShoreCleanGain

/- §2.1. Separate the two failure conditions. Charge a row cut only
once the one-sided column test has succeeded off its allowed bad set. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m n : ℕ}

def penalty (μ : Measure X) (ν : Measure Y) (bad : Set X → Set Y → Prop)
    (A : Set X) (B : Set Y) : ℝ :=
  if bad A B then μ.real A * ν.real B else 0

def rowFail (μ : Measure X) (ν : Measure Y) (W : X × Y → ℝ) (p : Params)
    (A : Set X) (B : Set Y) : Prop :=
  ∃ S ⊆ A, MeasurableSet S ∧ p.u * μ.real A ≤ μ.real S ∧
    p.ε/2 < |density μ ν W S B - density μ ν W A B|

def colFail (μ : Measure X) (ν : Measure Y) (W : X × Y → ℝ) (p : Params)
    (A : Set X) (B : Set Y) : Prop :=
  ∃ S ⊆ A, MeasurableSet S ∧ ∃ T ⊆ B, MeasurableSet T ∧
    p.u * μ.real A ≤ μ.real S ∧ p.v * ν.real B ≤ ν.real T ∧
    p.ε/2 < |density μ ν W S T - density μ ν W S B|

variable (μ : Measure X) (ν : Measure Y) (W : X × Y → ℝ) (p : Params)
  (P : Partition X m) (Q : Partition Y n)

def rowBad := total P Q (penalty μ ν (rowFail μ ν W p))
def colBad := total P Q (penalty μ ν (colFail μ ν W p))

theorem bad_split : weight μ ν W p P Q ≤ rowBad μ ν W p P Q + colBad μ ν W p P Q := by
  unfold weight rowBad colBad total
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h0 : 0 ≤ μ.real (P.cell i) * ν.real (Q.cell j) :=
    mul_nonneg measureReal_nonneg measureReal_nonneg
  by_cases he : OK μ ν W p (P.cell i) (Q.cell j)
  · rw [if_pos he]
    unfold penalty
    split_ifs <;> linarith
  rw [if_neg he]
  unfold penalty
  split
  · split <;> linarith
  rename_i hA
  split
  · linarith
  rename_i hB
  exfalso
  apply he
  intro S hs hS T ht hT hu hv
  have h1 : |density μ ν W S (Q.cell j) - density μ ν W (P.cell i) (Q.cell j)| ≤ p.ε/2 :=
    le_of_not_gt fun h => hA ⟨S,hs,hS,hu,h⟩
  have h2 : |density μ ν W S T - density μ ν W S (Q.cell j)| ≤ p.ε/2 :=
    le_of_not_gt fun h => hB ⟨S,hs,hS,T,ht,hT,hu,hv,h⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add h2 h1).trans_eq (by ring))

def rowRate (p : Params) := p.b*p.u*p.ε^2/8
def colRate (p : Params) := p.b*p.u*p.v*p.ε^2/8

theorem row_cost {W : X × Y → ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Kernel W) (hu : 0 < p.u) (he : 0 < p.ε) (hbad : p.b/2 < rowBad μ ν W p P Q) :
    ∃ R : Partition X (m*2^n),
      total P Q (blockEnergy μ ν W) + rowRate p ≤ total R Q (blockEnergy μ ν W) := by
  let F := rowFail μ ν W p
  let E := blockEnergy μ ν W
  let g := penalty μ ν F
  let k := (p.ε/2)^2 * p.u
  have wit (i : Fin m) (j : Fin n) : ∃ S ⊆ P.cell i, MeasurableSet S ∧
      (F (P.cell i) (Q.cell j) →
        p.u * μ.real (P.cell i) ≤ μ.real S ∧ p.ε/2 <
        |density μ ν W S (Q.cell j) - density μ ν W (P.cell i) (Q.cell j)|) := by
    by_cases hf : F (P.cell i) (Q.cell j)
    · obtain ⟨S,hs,hS,ha,hb⟩ := hf
      exact ⟨S,hs,hS,fun _ => ⟨ha,hb⟩⟩
    · exact ⟨∅,Set.empty_subset _,MeasurableSet.empty,fun ht => (hf ht).elim⟩
  choose U hU hm ht using wit
  obtain ⟨R,hr⟩ := P.cut hm
  let G := fun i j => E (P.cell i) (Q.cell j) + k*g (P.cell i) (Q.cell j)
  refine ⟨R,le_trans ?_ (total_rows P Q R hr E G ?_)⟩
  · unfold G
    simp only [sum_add_distrib,← mul_sum]
    have hh : rowRate p ≤ k * rowBad μ ν W p P Q :=
      le_trans (le_of_eq (by unfold rowRate k;ring) : rowRate p ≤ k*(p.b/2))
        (mul_le_mul_of_nonneg_left hbad.le (by unfold k;positivity))
    exact add_le_add le_rfl hh
  intro i j
  have hs := atom_split (P.measurable i) (hm i)
  unfold G g penalty
  split
  · rename_i hf
    obtain ⟨ha,hb⟩ := ht i j hf
    refine le_trans ?_ (h.row_gain μ ν hs j (hU i j) (by positivity : 0 ≤ p.ε/2) hb.le)
    exact add_le_add le_rfl (le_trans (le_of_eq (by unfold k;ring) :
      k * (μ.real (P.cell i)*ν.real (Q.cell j)) ≤
        (p.ε/2)^2 * (p.u * μ.real (P.cell i) * ν.real (Q.cell j)))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha measureReal_nonneg) (sq_nonneg _)))
  · rw [mul_zero,add_zero]
    exact h.rows_mono μ ν hs _

end Shores

#print axioms Shores.bad_split
#print axioms Shores.row_cost
end
end RegularityTowerHeight
