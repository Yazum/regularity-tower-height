import Papers.RegularityTowerHeight.Binning

/- U3: a bounded search by increments of two monotone energies. -/
namespace RegularityTowerHeight
open Finset
noncomputable section

def steps (ξ : ℝ) := ⌊2 / ξ^2⌋₊ + 1
def factor (k : ℕ) := 4^(k^2) * 2^k
def nextBound (ξ : ℝ) (k : ℕ) := k * (bins ξ)^k * (factor k)^(steps ξ)

variable {X : Type*} [Fintype X] [DecidableEq X]

def Cuts (W : X × X → ℝ) (ξ : ℝ) (P Q : Cells X) :=
  LocalCut P P (fun z => W z - step Q Q W z) ξ ∧
  ∀ A : Cells X, A.parts.card ≤ P.parts.card →
    LocalCut A Q (fun z => W z - column Q W z) ξ

def Ready (W : X × X → ℝ) (ξ : ℝ) (P Q : Cells X) :=
  Finer Q P ∧ (∀ z, |column P W z - step Q P W z| ≤ ξ) ∧ Cuts W ξ P Q

variable [Nonempty X] {W : X × X → ℝ} {ξ : ℝ} {P Q : Cells X}

theorem improve (h : Finer Q P) (hξ : 0 < ξ) (hfail : ¬ Cuts W ξ P Q) :
    ∃ R, Finer R Q ∧ R.parts.card ≤ Q.parts.card * factor P.parts.card ∧
      potential Q W + ξ^2 < potential R W := by
  by_cases hlocal : LocalCut P P (fun z => W z - step Q Q W z) ξ
  · obtain ⟨A,hA⟩ := not_forall.mp (fun h' => hfail ⟨hlocal,h'⟩)
    obtain ⟨ha,hbad⟩ := Classical.not_imp.mp hA
    obtain ⟨R,hr,hsize,hgain⟩ := improve_column hξ hbad
    refine ⟨R,hr,hsize.trans (Nat.mul_le_mul_left _ ?_),hgain⟩
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  · obtain ⟨R,hr,hsize,hgain⟩ := improve_both h hξ hlocal
    exact ⟨R,hr,hsize.trans (Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_right _ (by positivity))),hgain⟩

theorem finish_cuts (hw : ∀ z, |W z| ≤ 1) (hξ : 0 < ξ) (h : Finer Q P)
    (n : ℕ) (hn : 2 < potential Q W + n * ξ^2) :
    ∃ R, Finer R Q ∧ R.parts.card ≤ Q.parts.card * (factor P.parts.card)^n ∧ Cuts W ξ P R := by
  induction n generalizing Q with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hn
    exact ((potential_le Q W hw).not_gt hn).elim
  | succ n ih =>
    by_cases hc : Cuts W ξ P Q
    · exact ⟨Q,Finer.refl _,Nat.le_mul_of_pos_right _ (by unfold factor; positivity),hc⟩
    obtain ⟨R,hr,hsize,hgain⟩ := improve h hξ hc
    rw [Nat.cast_succ] at hn
    obtain ⟨S,hs,hc',hc''⟩ := ih (hr.trans h) (by linarith)
    refine ⟨S,hs.trans hr,hc'.trans ?_,hc''⟩
    rw [pow_succ',← mul_assoc]
    exact Nat.mul_le_mul_right _ hsize

/-- Each old pair of blocks can have its own signed rectangle.
All row partitions with at most as many classes as P are covered. -/
theorem U3 (P : Cells X) (hw : ∀ z, 0 ≤ W z ∧ W z ≤ 1) (hξ : 0 < ξ) :
    ∃ R : Cells X, R.parts.card ≤ nextBound ξ P.parts.card ∧ Ready W ξ P R := by
  obtain ⟨Q,hq,hsize,hbins⟩ := bin_rows P hw hξ
  have habs (z) : |W z| ≤ 1 := by rw [abs_of_nonneg (hw z).1]; exact (hw z).2
  have hsteps : 2 < (steps ξ : ℝ) * ξ^2 := by
    rw [← div_lt_iff₀ (by positivity : 0 < ξ^2),steps,Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  obtain ⟨R,hr,hcount,hcuts⟩ := finish_cuts habs hξ hq (steps ξ)
    (by linarith only [hsteps,potential_nonneg Q W])
  exact ⟨R,hcount.trans (Nat.mul_le_mul_right _ hsize),hr.trans hq,hbins R hr,hcuts⟩

#print axioms finish_cuts
#print axioms U3
end
end RegularityTowerHeight
