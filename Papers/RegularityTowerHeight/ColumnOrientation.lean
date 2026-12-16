import Papers.RegularityTowerHeight.ColumnResidual
import Papers.RegularityTowerHeight.Orientation

/- v2 §2.4. Use the transpose strictly below the diagonal and the next column level on it. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] [DecidableEq X] {C : ℕ → Cells X}
    {W M : X × X → ℝ} {ξ : ℝ} {L : ℕ}

def equalTerm (C : ℕ → Cells X) (W : X × X → ℝ) (i j : ℕ) (z : X × X) (f g : X → ℝ) :=
  if i = j then |testRect C i j z f g (jump C W i)| else 0

theorem oriented (hc : ∀ i, Finer (C (i+1)) (C i)) (i j : ℕ)
    (z : X × X) {f g : X → ℝ} (hf : Bounded f) (hg : Bounded g)
    (hm : ∀ w, |column (C j) W w - project (full C 0) W w| ≤ M w) :
    |testRect C i j z f g (centered C W z)| ≤
      |testRect C i j z f g (remainder C W i j)| +
      drift C M i j z f g + equalTerm C W i j z f g := by
  have hh := drift_bound hc i j z hf hg hm
  unfold testRect at hh
  change |integral₂ _ _ (fun w => column (C j) W w - project (full C 0) W z) f g| ≤ _ at hh
  rw [integral_sub] at hh
  by_cases e : i = j
  · subst j
    unfold equalTerm testRect remainder centered jump
    simp only [ite_true,integral_sub]
    refine (abs_sub_le _ (integral₂ (cond (C i) z.1) (cond (C i) z.2)
      (column (C (i+1)) W) f g) _).trans ?_
    have h := abs_sub_le (integral₂ (cond (C i) z.1) (cond (C i) z.2) (column (C (i+1)) W) f g)
      (integral₂ (cond (C i) z.1) (cond (C i) z.2) (column (C i) W) f g)
      (integral₂ (cond (C i) z.1) (cond (C i) z.2) (fun _ => project (full C 0) W z) f g)
    linarith only [h,hh]
  · unfold equalTerm testRect remainder centered
    simp only [if_neg e,integral_sub,add_zero]
    exact (abs_sub_le _ _ _).trans (add_le_add le_rfl hh)

theorem both_directions [Nonempty X] (h : ChainClean C W ξ)
    (hs : ∀ z, W z.swap = W z) (hM : ∀ z, 0 ≤ M z)
    (hm : ∀ j < L, ∀ w, |column (C j) W w - project (full C 0) W w| ≤ M w)
    (i j : Fin L) :
    ∃ R : X × X → ℝ, volume (uniform (X × X)) R ≤ ξ ∧ (∀ z, 0 ≤ R z) ∧
      ∀ z f g, Bounded f → Bounded g →
        |testRect C i j z f g (centered C W z)| ≤ R z + drift C M i j z f g +
          drift C M j i z.swap g f + equalTerm C W i j z f g := by
  have hz : Bounded (fun _ : X => (0:ℝ)) := fun _ => ⟨le_rfl,zero_le_one⟩
  rcases le_or_gt i.val j.val with hij | hij
  · obtain ⟨R,hr,ht⟩ := residual h hij
    refine ⟨R,hr,fun z => (abs_nonneg _).trans (ht z _ _ hz hz),?_⟩
    intro z f g hf hg
    refine (oriented h.nested i j z hf hg (hm _ j.isLt)).trans ?_
    exact add_le_add ((add_le_add (ht z f g hf hg) le_rfl).trans
      (le_add_of_nonneg_right (drift_nonneg hM C j i z.swap hg hf))) le_rfl
  · obtain ⟨R,hr,ht⟩ := residual h hij.le
    refine ⟨fun z => R z.swap,(vol_swap R).trans_le hr,
      fun z => (abs_nonneg _).trans (ht z.swap _ _ hz hz),?_⟩
    intro z f g hf hg
    rw [test_flip hs]
    refine (oriented h.nested j i z.swap hg hf (hm _ i.isLt)).trans ?_
    simp only [equalTerm,if_neg hij.ne,if_neg hij.ne',add_zero]
    exact add_le_add (le_add_of_le_of_nonneg (ht z.swap g f hg hf)
      (drift_nonneg hM C i j z hf hg)) le_rfl
end V2

#print axioms V2.oriented
#print axioms V2.both_directions
end
end RegularityTowerHeight
