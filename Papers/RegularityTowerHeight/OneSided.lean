import Papers.RegularityTowerHeight.Witness

/- v2 Lemma 2.1 on a finite uniform probability space. Pay only for the energy of the column projection. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] [DecidableEq X]
    {P Q R : Cells X} {W : X × X → ℝ} {ξ : ℝ}

def clean (P Q : Cells X) (W : X × X → ℝ) (ξ : ℝ) :=
  LocalCut P Q (fun z => W z - column Q W z) ξ

def vertical (Q : Cells X) (W : X × X → ℝ) := index (blocks (points X) Q) W

variable [Nonempty X]

theorem improve_vertical (hξ : 0 < ξ) (hf : ¬ clean P Q W ξ) :
    ∃ R, Finer R Q ∧ R.parts.card ≤ Q.parts.card * 2^P.parts.card ∧
      vertical Q W + ξ^2 < vertical R W := by
  unfold clean LocalCut at hf
  obtain ⟨w,hw⟩ := not_forall.mp hf
  obtain ⟨R,hr,hs,hc⟩ := w.refine_column
  have ht := lt_of_not_ge hw
  have hg := index_gain ((Finer.refl (points X)).blocks hr) W w.read hc w.read_bound
  have hh := pow_lt_pow_left₀ ht hξ.le (by decide : (2:ℕ) ≠ 0)
  exact ⟨R,hr,hs,by unfold vertical;unfold column step at hh;linarith only [hh,hg]⟩

theorem refine_steps (hW : ∀ z, |W z| ≤ 1) (hξ : 0 < ξ) (P : Cells X)
    (n : ℕ) (hn : 1 < vertical Q W + ((n:ℝ)+1)*ξ^2) :
    ∃ R, Finer R Q ∧ R.parts.card ≤ Q.parts.card * 2^(P.parts.card*n) ∧ clean P R W ξ := by
  induction n generalizing Q with
  | zero =>
    refine ⟨Q,Finer.refl _,by simp,?_⟩
    by_contra hf
    obtain ⟨R,_,_,he⟩ := improve_vertical hξ hf
    have ht : vertical R W ≤ 1 := (index_le _ W).trans (squareAvg_le hW)
    norm_num at hn
    linarith only [hn,he,ht]
  | succ n ih =>
    by_cases hc : clean P Q W ξ
    · exact ⟨Q,Finer.refl _,Nat.le_mul_of_pos_right _ (by positivity),hc⟩
    obtain ⟨R,hr,hs,hg⟩ := improve_vertical hξ hc
    rw [Nat.cast_succ] at hn
    obtain ⟨S,hS,hsize,hc'⟩ := ih (Q := R) (by linarith only [hn,hg])
    refine ⟨S,hS.trans hr,hsize.trans ?_,hc'⟩
    rw [Nat.mul_succ,add_comm (P.parts.card*n),pow_add,← mul_assoc]
    exact Nat.mul_le_mul_right _ hs

theorem one_sided (hW : ∀ z, |W z| ≤ 1) (hξ : 0 < ξ) (P Q : Cells X) :
    ∃ R, Finer R Q ∧ R.parts.card ≤ Q.parts.card * 2^(P.parts.card*⌊1/ξ^2⌋₊) ∧ clean P R W ξ := by
  apply refine_steps hW hξ
  have h := (div_lt_iff₀ (sq_pos_of_pos hξ)).mp (Nat.lt_floor_add_one (1/ξ^2))
  exact h.trans_le (le_add_of_nonneg_left (squareAvg_nonneg _))
end V2

#print axioms V2.improve_vertical
#print axioms V2.refine_steps
#print axioms V2.one_sided
end
end RegularityTowerHeight
