import Papers.RegularityTowerHeight.VerticalMax
import Papers.RegularityTowerHeight.Residual

/- v2 §2.4. Coarsen the rows at j−1 or the columns at i. Neither step costs extra error. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] [DecidableEq X] {C : ℕ → Cells X}
    {W M : X × X → ℝ} {ξ : ℝ} {L : ℕ}

def remainder (C : ℕ → Cells X) (W : X × X → ℝ) (i j : ℕ) (w : X × X) :=
  W w - (if i = j then column (C (j+1)) W w else column (C j) W w)

theorem residual [Nonempty X] (h : ChainClean C W ξ) {i j : ℕ} (hij : i ≤ j) :
    ∃ R : X × X → ℝ, volume (uniform (X × X)) R ≤ ξ ∧
      ∀ z f g, Bounded f → Bounded g → |testRect C i j z f g (remainder C W i j)| ≤ R z := by
  rcases hij.eq_or_lt with rfl | hlt
  · obtain ⟨R,hr,ht⟩ := (coarsen (h.cut i) (Finer.refl _) (h.nested i)).majorant
    refine ⟨R,hr,?_⟩
    intro z f g hf hg
    unfold testRect remainder
    simp only [ite_true]
    exact ht z.1 z.2 f g hf hg
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hrow := finer_chain h.nested (by omega : i ≤ k)
    obtain ⟨R,hr,ht⟩ := (coarsen (h.cut k) hrow (Finer.refl _)).majorant
    refine ⟨R,hr,?_⟩
    intro z f g hf hg
    unfold testRect remainder
    simp only [if_neg hlt.ne]
    exact ht z.1 z.2 f g hf hg

theorem drift_bound (hc : ∀ i, Finer (C (i+1)) (C i)) {M : X × X → ℝ}
    (i j : ℕ) (z : X × X) {f g : X → ℝ} (hf : Bounded f) (hg : Bounded g)
    (hm : ∀ w, |project (axes C j) W w - project (full C 0) W w| ≤ M w) :
    |testRect C i j z f g (fun w => project (axes C j) W w - project (full C 0) W z)| ≤
      drift C M i j z f g := by
  apply integral_major (condLaw _ _) (condLaw _ _) hf hg
  intro x y hx hy
  have hy' := cond_support hy
  have h1 := project_const (axes C j) W (x := (x,y)) (y := (x,z.2))
    ((blocks_eq _ _ _ _).mpr ⟨rfl,hy'⟩)
  have h2 := project_const (full C 0) W (x := (x,z.2)) (y := z)
    ((blocks_eq _ _ _ _).mpr ⟨finer_chain hc (Nat.zero_le i) (cond_support hx),rfl⟩)
  simpa only [h1,h2] using hm (x,z.2)
end V2

#print axioms V2.residual
#print axioms V2.drift_bound
end
end RegularityTowerHeight
