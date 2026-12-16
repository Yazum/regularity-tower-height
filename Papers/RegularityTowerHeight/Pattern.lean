import Papers.RegularityTowerHeight.ChargeSignal

/- v2 (3.4)–(3.6). Heterogeneous type spaces and a signed summand at one level. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y : Type*} [Fintype X] [Fintype Y] {s : ℕ}
    {μ : X → ℝ} {ν : Y → ℝ} {P : SitePrediction μ (Fin s)} {Q : SitePrediction ν (Fin s)}

/-- A level may have its own type spaces, including singleton old-label spaces at resets. -/
structure Pattern (X Y : Type*) where
  T : Type
  V : Type
  H : Type
  K : Type
  [ft : Fintype T]
  [fv : Fintype V]
  [fh : Fintype H]
  [fk : Fintype K]
  [nt : Nonempty T]
  [nv : Nonempty V]
  L : X → T
  M : Y → V
  f : T → H
  g : V → K
  D : Tables T V H K

attribute [instance] Pattern.ft Pattern.fv Pattern.fh Pattern.fk Pattern.nt Pattern.nv

namespace Pattern
variable (E E' : Pattern X Y)

def signal (x : X) (y : Y) := E.D.signal E.f E.g (E.L x) (E.M y)
def good (u p q r : ℝ) := GoodTables E.f E.g E.D (u^2) p q r

def separate (P : SitePrediction μ (Fin s)) (Q : SitePrediction ν (Fin s)) :=
  SiteUniform P (fun x => (E.L x,E'.L x)) ∧ SiteUniform Q (fun y => (E.M y,E'.M y))

def term (P : SitePrediction μ (Fin s)) (σ : Fin s → Y → ℝ) (x : X) (y : Y) :=
  σ (P.site x) y * E.signal x y

omit [Fintype X] [Fintype Y] in
theorem binary (x : X) (y : Y) : E.signal x y = 0 ∨ E.signal x y = 1 :=
  signal_bit E.D E.f E.g _ _

omit [Fintype Y] in
theorem term_abs (σ : Fin s → Y → ℝ) (hσ : ∀ z y, σ z y = 1 ∨ σ z y = -1)
    (x : X) (y : Y) : |E.term P σ x y| ≤ 1 := by
  rcases hσ (P.site x) y with h|h <;> rcases E.binary x y with k|k <;> norm_num [term,h,k]

omit [Fintype Y] in
theorem term_sq (σ : Fin s → Y → ℝ) (hσ : ∀ z y, σ z y = 1 ∨ σ z y = -1)
    (x : X) (y : Y) : E.term P σ x y * E.term P σ x y = E.signal x y := by
  rcases hσ (P.site x) y with h|h <;> rcases E.binary x y with k|k <;> norm_num [term,h,k]

end Pattern
end V2

#print axioms V2.Pattern.binary
#print axioms V2.Pattern.term_abs
#print axioms V2.Pattern.term_sq
end
end RegularityTowerHeight
