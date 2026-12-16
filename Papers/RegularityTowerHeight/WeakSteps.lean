import Papers.RegularityTowerHeight.Weak

/- v2 §5.1. Frieze–Kannan refinement on whole vertices, including rectangular matrices on equal shores. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {P Q : Cells X} {W : X × X → ℝ} {ξ : ℝ}

theorem cut_steps (hw : ∀ z, |W z| ≤ 1) (hξ : 0 < ξ) (hp : P.parts.card ≤ 1)
    (h : Finer Q P) (n : ℕ) (hn : 1 < index (blocks Q Q) W + n * ξ^2) :
    ∃ R : Cells X, R.parts.card ≤ Q.parts.card * 4^n ∧
      LocalCut P P (fun z => W z - step R R W z) ξ := by
  induction n generalizing Q with
  | zero =>
    have ht := (index_le (blocks Q Q) W).trans (squareAvg_le hw)
    norm_num at hn
    exact (ht.not_gt hn).elim
  | succ n ih =>
    by_cases hf : LocalCut P P (fun z => W z - step Q Q W z) ξ
    · exact ⟨Q,Nat.le_mul_of_pos_right _ (by positivity),hf⟩
    unfold LocalCut at hf
    obtain ⟨w,hw'⟩ := not_forall.mp hf
    obtain ⟨R,hr,hs,hc⟩ := w.refine_both h
    have hg := index_gain (hr.blocks hr) W w.read hc w.read_bound
    have ht := pow_lt_pow_left₀ (lt_of_not_ge hw') hξ.le (by decide : (2:ℕ) ≠ 0)
    unfold step at ht
    rw [Nat.cast_succ] at hn
    obtain ⟨S,hc',hh⟩ := ih (hr.trans h) (by linarith only [hn,hg,ht])
    refine ⟨S,hc'.trans ?_,hh⟩
    have hu : 4^(P.parts.card^2) ≤ (4:ℕ) :=
      (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.pow_le_pow_left hp 2)).trans (by decide)
    rw [pow_succ',← mul_assoc]
    exact Nat.mul_le_mul_right _ (hs.trans (Nat.mul_le_mul_left _ hu))

def weakCount (ξ : ℝ) : ℕ := 4^(⌈1/ξ^2⌉₊+1)

theorem weak_steps (hw : Bounded W) (hξ : 0 < ξ) :
    ∃ H : Cells X, H.parts.card ≤ weakCount ξ ∧ Bounded (step H H W) ∧
      Weak W (step H H W) ξ := by
  have hc : (trivialCells X).parts.card ≤ 1 :=
    (split_size (fun _ : X => ())).trans (by simp)
  have hW : ∀ z, |W z| ≤ 1 := fun z => (abs_of_nonneg (hw z).1).trans_le (hw z).2
  have hn : 1 < ((⌈1/ξ^2⌉₊+1:ℕ):ℝ)*ξ^2 := by
    rw [← div_lt_iff₀ (by positivity : 0 < ξ^2),Nat.cast_add_one]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  obtain ⟨H,hs,hr⟩ := cut_steps hW hξ hc (Finer.refl _) (⌈1/ξ^2⌉₊+1)
    (hn.trans_le (le_add_of_nonneg_left (squareAvg_nonneg _)))
  refine ⟨H,hs.trans ((Nat.mul_le_mul_right _ hc).trans_eq (one_mul _)),
    project_bounds _ W hw,?_⟩
  obtain ⟨M,hm,ht⟩ := hr.majorant
  intro f g hf hg
  have hle (z : X × X) :
      |integral₂ (uniform X) (uniform X) (fun w => W w - step H H W w) f g| ≤ M z := by
    simpa only [trivial_cond] using ht z.1 z.2 f g hf hg
  exact ((unifLaw _).const _).symm.trans_le (((unifLaw _).mono hle).trans hm)
end V2

#print axioms V2.cut_steps
#print axioms V2.weak_steps
end
end RegularityTowerHeight
