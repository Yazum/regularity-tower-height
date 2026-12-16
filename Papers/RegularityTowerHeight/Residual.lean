import Papers.RegularityTowerHeight.Rectangles
import Papers.RegularityTowerHeight.LocalCut

/- U4. The remainder estimate is uniform over fractional tests. In the
strict case U3 is applied at j-1, with the earlier row partition at i. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {C : ℕ → Cells X}
  {W : X × X → ℝ} {ξ : ℝ}

def remainder (C : ℕ → Cells X) (W : X × X → ℝ) (i j : ℕ) (w : X × X) :=
  W w - (if i = j then project (full C (j+1)) W w else project (half C j) W w)

def testRect (C : ℕ → Cells X) (i j : ℕ) (z : X × X) (f g : X → ℝ) (D : X × X → ℝ) :=
  integral₂ (cond (C i) z.1) (cond (C j) z.2) D f g

theorem Ready.nested (h : ∀ i, Ready W ξ (C i) (C (i+1))) :
    ∀ i, Finer (C (i+1)) (C i) := fun i => (h i).1

theorem residual [Nonempty X] (h : ∀ i, Ready W ξ (C i) (C (i+1)))
    (hξ : 0 ≤ ξ) {i j : ℕ} (hij : i ≤ j) :
    ∃ R : X × X → ℝ, volume (uniform (X × X)) R ≤ 2*ξ ∧
      ∀ z f g, Bounded f → Bounded g → |testRect C i j z f g (remainder C W i j)| ≤ R z := by
  rcases hij.eq_or_lt with rfl | hlt
  · obtain ⟨R,hr,ht⟩ := (h i).2.2.1.majorant
    refine ⟨R,by linarith,?_⟩
    intro z f g hf hg
    unfold testRect remainder
    simp only [ite_true]
    exact ht z.1 z.2 f g hf hg
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hcard := (finer_chain (Ready.nested h) (by omega : i ≤ k)).card
    obtain ⟨R,hr,ht⟩ := ((h k).2.2.2 (C i) hcard).majorant
    refine ⟨fun z => R z + ξ,?_,?_⟩
    · rw [vol_add,(unifLaw _).const]
      linarith
    intro z f g hf hg
    have a := ht z.1 z.2 f g hf hg
    have b := integral_uniform (condLaw (C i) z.1) (condLaw (C (k+1)) z.2) hf hg hξ
      (D := fun w => column (C (k+1)) W w - project (half C (k+1)) W w) (h (k+1)).2.1
    rw [integral_sub] at a b
    unfold testRect remainder
    simp only [if_neg hlt.ne,integral_sub]
    exact (abs_sub_le _ _ _).trans (add_le_add a b)

theorem cond_support {P : Cells X} {x y : X} (h : cond P x y ≠ 0) :
    P.part y = P.part x := by
  refine (P.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x)).mp ?_
  by_contra h'
  exact h (if_neg h')

def drift (C : ℕ → Cells X) (M : X × X → ℝ) (i j : ℕ)
    (z : X × X) (f g : X → ℝ) :=
  dot (cond (C i) z.1) (fun x => M (x,z.2)) f * volume (cond (C j) z.2) g

theorem drift_nonneg {M : X × X → ℝ} (hM : ∀ z, 0 ≤ M z)
    (C : ℕ → Cells X) (i j : ℕ) (z : X × X) {f g : X → ℝ}
    (hf : Bounded f) (hg : Bounded g) : 0 ≤ drift C M i j z f g :=
  mul_nonneg (sum_nonneg fun x _ => mul_nonneg (cond_nonneg _ _ x)
    (mul_nonneg (hM _) (hf x).1)) (volume_nonneg (cond_nonneg _ _) hg)

theorem drift_bound (hc : ∀ i, Finer (C (i+1)) (C i)) {M : X × X → ℝ}
    (i j : ℕ) (z : X × X) {f g : X → ℝ} (hf : Bounded f) (hg : Bounded g)
    (hm : ∀ w, |project (half C j) W w - project (full C 0) W w| ≤ M w) :
    |testRect C i j z f g (fun w => project (half C j) W w - project (full C 0) W z)| ≤
      drift C M i j z f g := by
  apply integral_major (condLaw _ _) (condLaw _ _) hf hg
  intro x y hx hy
  have hy' := cond_support hy
  have h1 := project_const (half C j) W (x := (x,y)) (y := (x,z.2))
    ((blocks_eq _ _ _ _).mpr ⟨rfl,hy'⟩)
  have h2 := project_const (full C 0) W (x := (x,z.2)) (y := z)
    ((blocks_eq _ _ _ _).mpr ⟨finer_chain hc (Nat.zero_le i) (cond_support hx),rfl⟩)
  simpa only [h1,h2] using hm (x,z.2)

#print axioms residual
#print axioms drift_bound
end
end RegularityTowerHeight
