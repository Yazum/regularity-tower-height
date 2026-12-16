import Papers.RegularityTowerHeight.Coincidence
import Papers.RegularityTowerHeight.FixFactor
import Papers.RegularityTowerHeight.BitError

/- v2 (3.4) and Lemma 3.1. All subsets of six entries, including coincidence factors. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y A B : Type*} (f : X → A) (g : Y → B)

/-- Rows and columns are whole types. The maps f,g read just the old labels. -/
structure Tables (X Y A B : Type*) where
  D : A × B → Bool
  P : X × B → Bool
  Q : A × Y → Bool

def old (z : X × Y) := (f z.1,g z.2)
def row (z : X × Y) := (z.1,g z.2)
def col (z : X × Y) := (f z.1,z.2)

def Tables.signal (T : Tables X Y A B) (x : X) (y : Y) :=
  bit (T.D (f x,g y))*bit (T.P (x,g y))*bit (T.Q (f x,y))

def Tables.product (T : Tables X Y A B) (m : Masks) (z : Copies X Y) :=
  readPair (old f g) m.1 T.D z * readPair (row g) m.2.1 T.P z * readPair (col f) m.2.2 T.Q z

def target (d p q : ℝ) (m : Masks) (z : Copies X Y) :=
  readMean (old f g) d m.1 z * readMean (row g) p m.2.1 z * readMean (col f) q m.2.2 z

def GoodTables [Fintype X] [Fintype Y] (T : Tables X Y A B) (d p q r : ℝ) :=
  ∀ m μ ν, Subcoupling μ → Subcoupling ν →
    |volume (tensor μ ν) (fun z => T.product f g m z - target f g d p q m z)| ≤ r

def coefficient (p q : ℝ) (m : Masks) (ij : Kind × Kind) :=
  pairMean p m.2.1 (ij.1 = some true ∧ ij.2 ≠ none) *
    pairMean q m.2.2 (ij.1 ≠ none ∧ ij.2 = some true)

theorem coefficient_apply (p q : ℝ) (m : Masks) (z : Copies X Y) :
    coefficient p q m (kind f z.1,kind g z.2) =
      readMean (row g) p m.2.1 z * readMean (col f) q m.2.2 z := by
  simp only [coefficient,kind_type,kind_old,readMean,row,col,endpoint,pick,if_true,
    Bool.false_eq_true,if_false,Prod.mk.injEq]

theorem factor_bounds {I : Type*} (r : X × Y → I) (b : Choices) (Z : I → Bool) :
    Bounded (readPair r b Z) := fun _ => sampled_range _ _ _ _

theorem mean_bounds {I : Type*} (r : X × Y → I) (b : Choices) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) : Bounded (readMean r p b) :=
  fun _ => pairMean_range hp hp' _ _

theorem coefficient_bounds {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (m : Masks) : Bounded (coefficient p q m) := by
  unfold coefficient
  exact Bounded.prod (fun _ => pairMean_range hp hp' _ _) (fun _ => pairMean_range hq hq' _ _)

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem first_error {D : A × B → Bool} {d p q r : ℝ}
    (hf : UniformMap f) (hg : UniformMap g)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (m : Masks) {μ : X × X → ℝ} {ν : Y × Y → ℝ} (hm : Subcoupling μ) (hn : Subcoupling ν)
    (hd : ∀ u v, Subcoupling u → Subcoupling v →
      |volume (tensor u v) (fun z => readPair id m.1 D z - readMean id d m.1 z)| ≤ r) :
    |volume (tensor μ ν) (fun z => (readMean (row g) p m.2.1 z * readMean (col f) q m.2.2 z) *
      (readPair (old f g) m.1 D z - readMean (old f g) d m.1 z))| ≤ 9*r := by
  have h := nine_tests hm hn hf hg _ _ (coefficient_bounds hp hp' hq hq' m) hd
  simp_rw [coefficient_apply] at h
  exact h
end V2

#print axioms V2.coefficient_apply
#print axioms V2.coefficient_bounds
#print axioms V2.first_error
end
end RegularityTowerHeight
