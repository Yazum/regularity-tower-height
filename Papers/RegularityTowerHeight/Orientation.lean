import Papers.RegularityTowerHeight.Residual
import Papers.RegularityTowerHeight.Diagonal

/- U4. Use the row estimate for i ≤ j, and transpose only if i > j.
In particular the diagonal increment occurs exactly once. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {C : ℕ → Cells X}
    {W M : X × X → ℝ} {ξ : ℝ} {L : ℕ}

def centered (C : ℕ → Cells X) (W : X × X → ℝ) (z w : X × X) :=
  W w - project (full C 0) W z

theorem center_flip (hs : ∀ z, W z.swap = W z) (C : ℕ → Cells X) (z : X × X) :
    project (full C 0) W z.swap = project (full C 0) W z := by
  unfold full
  rw [project_pair_sum,project_pair_sum,Prod.fst_swap,Prod.snd_swap,← Equiv.sum_comp (Equiv.prodComm X X)
    (fun w => tensor (cond (C 0) z.2) (cond (C 0) z.1) w * W w)]
  refine sum_congr rfl fun w _ => ?_
  change cond (C 0) z.2 w.2 * cond (C 0) z.1 w.1 * W w.swap = _
  rw [hs,mul_comm (cond (C 0) z.2 w.2)]
  rfl

theorem test_flip (hs : ∀ z, W z.swap = W z) (C : ℕ → Cells X) (i j : ℕ)
    (z : X × X) (f g : X → ℝ) :
    testRect C i j z f g (centered C W z) =
    testRect C j i z.swap g f (centered C W z.swap) := by
  unfold testRect centered
  rw [integral_swap]
  simp only [hs,center_flip hs,Prod.fst_swap,Prod.snd_swap]

def equalTerm (C : ℕ → Cells X) (W : X × X → ℝ) (i j : ℕ) (z : X × X) (f g : X → ℝ) :=
  if i = j then |testRect C i j z f g (increment C W i)| else 0

theorem oriented (hc : ∀ i, Finer (C (i+1)) (C i)) (i j : ℕ)
    (z : X × X) {f g : X → ℝ} (hf : Bounded f) (hg : Bounded g)
    (hm : ∀ w, |project (half C j) W w - project (full C 0) W w| ≤ M w) :
    |testRect C i j z f g (centered C W z)| ≤
      |testRect C i j z f g (remainder C W i j)| +
      drift C M i j z f g + equalTerm C W i j z f g := by
  have hh := drift_bound hc i j z hf hg hm
  unfold testRect at hh
  rw [integral_sub] at hh
  by_cases e : i = j
  · subst j
    unfold equalTerm testRect remainder centered increment
    simp only [ite_true,integral_sub]
    refine (abs_sub_le _ (integral₂ (cond (C i) z.1) (cond (C i) z.2)
      (project (full C (i+1)) W) f g) _).trans ?_
    have h := abs_sub_le (integral₂ (cond (C i) z.1) (cond (C i) z.2) (project (full C (i+1)) W) f g)
      (integral₂ (cond (C i) z.1) (cond (C i) z.2) (project (half C i) W) f g)
      (integral₂ (cond (C i) z.1) (cond (C i) z.2) (fun _ => project (full C 0) W z) f g)
    linarith only [h,hh]
  · unfold equalTerm testRect remainder centered
    simp only [if_neg e,integral_sub,add_zero]
    exact (abs_sub_le _ _ _).trans (add_le_add le_rfl hh)

theorem both_directions [Nonempty X] (h : ∀ i, Ready W ξ (C i) (C (i+1)))
    (hξ : 0 ≤ ξ) (hs : ∀ z, W z.swap = W z) (hM : ∀ z, 0 ≤ M z)
    (hm : ∀ j < L, ∀ w, |project (half C j) W w - project (full C 0) W w| ≤ M w)
    (i j : Fin L) :
    ∃ R : X × X → ℝ, volume (uniform (X × X)) R ≤ 2*ξ ∧ (∀ z, 0 ≤ R z) ∧
      ∀ z f g, Bounded f → Bounded g →
        |testRect C i j z f g (centered C W z)| ≤ R z + drift C M i j z f g +
          drift C M j i z.swap g f + equalTerm C W i j z f g := by
  have hz : Bounded (fun _ : X => (0:ℝ)) := fun _ => ⟨le_rfl,zero_le_one⟩
  rcases le_or_gt i.val j.val with hij | hij
  · obtain ⟨R,hr,ht⟩ := residual h hξ hij
    refine ⟨R,hr,fun z => (abs_nonneg _).trans (ht z _ _ hz hz),?_⟩
    intro z f g hf hg
    refine (oriented (Ready.nested h) i j z hf hg (hm _ j.isLt)).trans ?_
    exact add_le_add ((add_le_add (ht z f g hf hg) le_rfl).trans
      (le_add_of_nonneg_right (drift_nonneg hM C j i z.swap hg hf))) le_rfl
  · obtain ⟨R,hr,ht⟩ := residual h hξ hij.le
    refine ⟨fun z => R z.swap,(vol_swap R).trans_le hr,
      fun z => (abs_nonneg _).trans (ht z.swap _ _ hz hz),?_⟩
    intro z f g hf hg
    rw [test_flip hs]
    refine (oriented (Ready.nested h) j i z.swap hg hf (hm _ i.isLt)).trans ?_
    simp only [equalTerm,if_neg hij.ne,if_neg hij.ne',add_zero]
    exact add_le_add (le_add_of_le_of_nonneg (ht z.swap g f hg hf)
      (drift_nonneg hM C i j z hf hg)) le_rfl

#print axioms oriented
#print axioms both_directions
end
end RegularityTowerHeight
