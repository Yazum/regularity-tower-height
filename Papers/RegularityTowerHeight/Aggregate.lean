import Papers.RegularityTowerHeight.Orientation
import Papers.RegularityTowerHeight.Direction

/- U4. Sum over every ordered pair of hidden levels before imposing the
four thresholds. All bounds are independent of the chosen tests. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {L : ℕ} {d e : Fin L → ℝ} {X : Type*} [Fintype X]

def bill (d e : Fin L → ℝ) (F : Fin L → Fin L → ℝ) :=
  ∑ i, ∑ j, d i * e j * F i j

theorem bill_volume (d e : Fin L → ℝ) (F : Fin L → Fin L → ℝ) :
    bill d e F = volume (tensor d e) (fun q => F q.1 q.2) := by
  rw [volume,Fintype.sum_prod_type]
  rfl

theorem bill_flip (d e : Fin L → ℝ) (F : Fin L → Fin L → ℝ) :
    bill d e (fun i j => F j i) = bill e d F := by
  unfold bill
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm (d _)]

theorem bill_add (d e : Fin L → ℝ) (F G : Fin L → Fin L → ℝ) :
    bill d e (fun i j => F i j + G i j) = bill d e F + bill d e G := by
  simp only [bill,mul_add,sum_add_distrib]

theorem bill_abs (hd : Law d) (he : Law e) {F G : Fin L → Fin L → ℝ}
    (h : ∀ i j, |F i j| ≤ G i j) : |bill d e F| ≤ bill d e G := by
  rw [bill_volume,bill_volume]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
  have hp := (hd.prod he).pos q
  rw [abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (h _ _) hp

theorem bill_mean [Nonempty X] (hd : Law d) (he : Law e) (R : Fin L → Fin L → X → ℝ)
    {r : ℝ} (hr : ∀ i j, volume (uniform X) (R i j) ≤ r) :
    volume (uniform X) (fun z => bill d e (fun i j => R i j z)) ≤ r := by
  simp_rw [bill_volume]
  rw [vol_comm (uniform X) (tensor d e) (fun z q => R q.1 q.2 z)]
  exact ((hd.prod he).mono (g := fun _ => r) fun q => hr q.1 q.2).trans_eq
    ((hd.prod he).const _)

variable [DecidableEq X] {C : ℕ → Cells X} {W M : X × X → ℝ}

theorem bill_equal (C : ℕ → Cells X) (W : X × X → ℝ) (d e : Fin L → ℝ)
    (z : X × X) (f g : X → ℝ) :
    bill d e (fun i j => equalTerm C W i j z f g) =
    ∑ i, d i * e i * |testRect C i i z f g (increment C W i)| := by
  simp only [bill,equalTerm,Fin.val_inj,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {a : Ω → Fin L → ℝ} {r : ℕ} {δ ξ b B : ℝ}

theorem four_terms [Nonempty X] (h : ∀ i, Ready W ξ (C i) (C (i+1)))
    (hξ : 0 ≤ ξ) (hs : ∀ z, W z.swap = W z) (hM : ∀ z, 0 ≤ M z)
    (hm : ∀ j < L, ∀ w, |project (half C j) W w - project (full C 0) W w| ≤ M w)
    (ha : Shuffle p a r b B) (hb : 0 < b) (hδ : 0 < δ) (s t : Ω) :
    ∃ R : X × X → ℝ, volume (uniform (X × X)) R ≤ 2*ξ ∧ (∀ z, 0 ≤ R z) ∧
      ∀ z f g, Bounded f → Bounded g →
        volume (posterior C (a s) z.1) f = δ → volume (posterior C (a t) z.2) g = δ →
        ∃ x y w : ℝ, x^2 ≤ mainCost C M δ (a s) z ∧
          y^2 ≤ mainCost C M δ (a t) z.swap ∧ w^2 ≤ diagonalCost C W δ b r (a s) (a t) z ∧
          |integral₂ (posterior C (a s) z.1) (posterior C (a t) z.2)
            (centered C W z) f g| ≤ R z + x + y + w := by
  choose R hR h0 ht using both_directions h hξ hs hM hm
  have hd := ha.slots hb s
  have he := ha.slots hb t
  refine ⟨fun z => bill (a s) (a t) (fun i j => R i j z),bill_mean hd he R hR,?_,?_⟩
  · intro z
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hd.pos i) (he.pos j)) (h0 i j z)
  intro z f g hf hg hu hv
  let F := fun i j : Fin L => drift C M i j z f g
  let G := fun i j : Fin L => drift C M i j z.swap g f
  let D := fun i j : Fin L => equalTerm C W i j z f g
  refine ⟨bill (a s) (a t) F,bill (a t) (a s) G,bill (a s) (a t) D,?_,?_,?_,?_⟩
  · unfold bill F drift
    rw [main_sum C M z hv]
    exact main_sq C M hd z hf hu
  · unfold bill G drift
    rw [main_sum C M z.swap (f := g) (g := f) (e := a s) hu]
    exact main_sq C M he z.swap hg hv
  · unfold D
    rw [bill_equal]
    exact diagonal_sq W ha hδ hb s t z hf hg hu.le hv.le
  · have htest := bill_abs hd he (F := fun i j => testRect C i j z f g (centered C W z))
      (G := fun i j => R i j z + F i j + G j i + D i j) (fun i j => ht i j z f g hf hg)
    rw [bill_add,bill_add,bill_add,bill_flip _ _ G] at htest
    rw [posterior,posterior,integral_blend]
    exact htest

#print axioms bill_equal
#print axioms four_terms
end
end RegularityTowerHeight
