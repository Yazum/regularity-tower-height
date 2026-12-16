import Papers.RegularityTowerHeight.ColumnOrientation
import Papers.RegularityTowerHeight.ColumnDiagonal
import Papers.RegularityTowerHeight.Aggregate

/- v2 §2.4. Aggregate the four error bounds before forgetting the two sampled representatives. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] [DecidableEq X] {L : ℕ} {C : ℕ → Cells X} {W M : X × X → ℝ}

theorem bill_equal (C : ℕ → Cells X) (W : X × X → ℝ) (d e : Fin L → ℝ)
    (z : X × X) (f g : X → ℝ) :
    bill d e (fun i j => equalTerm C W i j z f g) =
    ∑ i, d i * e i * |testRect C i i z f g (jump C W i)| := by
  simp only [bill,equalTerm,Fin.val_inj,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]

variable [NeZero L] {δ ξ : ℝ}

theorem four_terms [Nonempty X] (h : ChainClean C W ξ)
    (hw : Bounded W) (hs : ∀ z, W z.swap = W z) (hM : ∀ z, 0 ≤ M z)
    (hm : ∀ j < L, ∀ w, |column (C j) W w - project (full C 0) W w| ≤ M w)
    (s t : Draws L) :
    ∃ R : X × X → ℝ, volume (uniform (X × X)) R ≤ ξ ∧ (∀ z, 0 ≤ R z) ∧
      ∀ z f g, Bounded f → Bounded g →
        volume (posterior C (cyclic s) z.1) f = δ → volume (posterior C (cyclic t) z.2) g = δ →
        ∃ x y w : ℝ, x^2 ≤ mainCost C M δ (cyclic s) z ∧
          y^2 ≤ mainCost C M δ (cyclic t) z.swap ∧ w^2 ≤ diagonalCost C W δ s t z ∧
          |integral₂ (posterior C (cyclic s) z.1) (posterior C (cyclic t) z.2)
            (centered C W z) f g| ≤ R z + x + y + w := by
  choose R hR h0 ht using both_directions h hs hM hm
  have hd := cyclic_law s
  have he := cyclic_law t
  refine ⟨fun z => bill (cyclic s) (cyclic t) (fun i j => R i j z),bill_mean hd he R hR,?_,?_⟩
  · intro z
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hd.pos i) (he.pos j)) (h0 i j z)
  intro z f g hf hg hu hv
  let F := fun i j : Fin L => drift C M i j z f g
  let G := fun i j : Fin L => drift C M i j z.swap g f
  let D := fun i j : Fin L => equalTerm C W i j z f g
  refine ⟨bill (cyclic s) (cyclic t) F,bill (cyclic t) (cyclic s) G,bill (cyclic s) (cyclic t) D,?_,?_,?_,?_⟩
  · unfold bill F drift
    rw [main_sum C M z hv]
    exact main_sq C M hd z hf hu
  · unfold bill G drift
    rw [main_sum C M z.swap (f := g) (g := f) (e := cyclic s) hu]
    exact main_sq C M he z.swap hg hv
  · unfold D
    rw [bill_equal]
    exact diagonal_sq hw s t z hf hg hu.le hv.le
  · have htest := bill_abs hd he (F := fun i j => testRect C i j z f g (centered C W z))
      (G := fun i j => R i j z + F i j + G j i + D i j) (fun i j => ht i j z f g hf hg)
    rw [bill_add,bill_add,bill_add,bill_flip _ _ G] at htest
    rw [posterior,posterior,integral_blend]
    exact htest
end V2

#print axioms V2.bill_equal
#print axioms V2.four_terms
end
end RegularityTowerHeight
