import Papers.RegularityTowerHeight.World
import Papers.RegularityTowerHeight.OrdinarySquare

/- v2 §4.1. Choose all ordinary tables before any split law, independently of the sign coordinates. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {θ : ℝ} {H ℓ : ℕ} {J : Type} (D : Scales (10^4*θ))

abbrev PairType (θ : ℝ) (i : ℕ) := Alphabet θ i × Alphabet θ (i+1)

abbrev OrdinaryTable (θ : ℝ) (i : ℕ) :=
  Tables (PairType θ i) (PairType θ i) (Alphabet θ i) (Alphabet θ i)

abbrev OrdinaryFamily (θ : ℝ) (H r : ℕ) := ∀ i : Fin H, Fin r → OrdinaryTable θ i.val

def IsOrdinary (B : OrdinaryFamily θ H D.r) :=
  ∀ i j, GoodTables Prod.fst Prod.fst (B i j) ((D.q j)^2) (D.prob j) (D.prob j) (θ^80)

theorem choose_ordinary (ht : Small θ) (H : ℕ) :
    ∃ B : OrdinaryFamily θ H D.r, IsOrdinary D B := by
  have h (i : Fin H) (j : Fin D.r) : ∃ B : OrdinaryTable θ i.val,
      GoodTables Prod.fst Prod.fst B ((D.q j)^2) (D.prob j) (D.prob j) (θ^80) :=
    ordinary_tables ht (ht.width i.val) rfl (D.prob_bounds j).1.le (D.prob_bounds j).2
      (D.positive j).le (D.one j)
  choose B hB using h
  exact ⟨B,hB⟩

variable [∀ i, NeZero (widths θ i)]

def ordinaryLevel (J : Type) (ℓ : ℕ) {r : ℕ} (B : OrdinaryFamily θ H r) (i : Fin H)
    (j : Fin r) : Pattern (World θ H ℓ J) (World θ H ℓ J) :=
  ordinaryPattern (label i.castSucc) (label i.succ) (B i j)

theorem ordinary_good (B : OrdinaryFamily θ H D.r) (h : IsOrdinary D B) (i : Fin H)
    (j : Fin D.r) :
    (ordinaryLevel J ℓ B i j).good (D.q j) (D.prob j) (D.prob j) (θ^80) :=
  h i j
end V2

#print axioms V2.choose_ordinary
#print axioms V2.ordinary_good
end
end RegularityTowerHeight
