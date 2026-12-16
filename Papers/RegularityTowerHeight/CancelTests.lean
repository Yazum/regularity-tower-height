import Papers.RegularityTowerHeight.ActivationLaw

/- v2 (3.9). Integrate out the selected group on the appropriate side. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y T V H K : Type*} [Fintype X] [Fintype Y] [Fintype T] [Fintype V]
    {s : ℕ} {μ : X → ℝ} {ν : Y → ℝ}
    {P : SitePrediction μ (Fin s)} {Q : SitePrediction ν (Fin s)}
    (A : Selection P) (B : Selection Q) (U : Fin s → Fin s → Prop)
    (L : X → T) (M : Y → V) {f : T → H} {g : V → K}
    {D : Tables T V H K} {d p q r : ℝ}
def LowerGroups (A : Selection P) (L : X → T) (f : T → H) (τ p : ℝ) :=
  ∀ i h, groupMass (A.atom i) (fun x => f (L x)) h = 0 ∨
    τ/p ≤ groupMass (A.atom i) (fun x => f (L x)) h

theorem bounded_bit (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by cases b <;> simp [bit]

def inverseRow (A : Selection P) (L : X → T) (M : Y → V) (D : Tables T V H K)
    (f : T → H) (g : V → K) (i : P.part.Label) (x : X) (y : Y) :=
  (rowSize A L f D i (f (L x)) (g (M y)))⁻¹

def inverseCol (B : Selection Q) (L : X → T) (M : Y → V) (D : Tables T V H K)
    (f : T → H) (g : V → K) (j : Q.part.Label) (x : X) (y : Y) :=
  (colSize B M g D j (f (L x)) (g (M y)))⁻¹

variable {τ : ℝ}

omit [Fintype T] [Fintype V] in
omit [Fintype Y] in
theorem row_cancel [Fintype H] (D : Tables T V H K) (g : V → K) (ht : 0 < τ)
    (hp : 0 < p) (hl : LowerGroups A L f τ p) (i : P.part.Label) (y : Y) :
    volume (A.atom i) (fun x => D.signal f g (L x) (M y) * inverseRow A L M D f g i x y) ≤
      p/τ * volume (A.atom i) (fun x => bit (D.D (f (L x),g (M y))) * bit (D.Q (f (L x),M y))) := by
  have hc := cancel_small (A.atom_pos i) (fun x => f (L x))
    (C := fun x => bit (D.P (L x,g (M y)))) (fun _ => bounded_bit _)
    (fun h => bit (D.D (h,g (M y))) * bit (D.Q (h,M y)))
    (fun _ => mul_nonneg (bounded_bit _).1 (bounded_bit _).1) ht hp (hl i)
  refine le_trans (le_of_eq (congrArg (volume (A.atom i)) (funext fun x => ?_))) hc
  simp only [Tables.signal,inverseRow,rowSize,rowTest,probeMass]
  ring

omit [Fintype T] [Fintype V] in
omit [Fintype X] in
theorem col_cancel [Fintype K] (D : Tables T V H K) (f : T → H) (ht : 0 < τ)
    (hq : 0 < q) (hl : LowerGroups B M g τ q) (j : Q.part.Label) (x : X) :
    volume (B.atom j) (fun y => D.signal f g (L x) (M y) * inverseCol B L M D f g j x y) ≤
      q/τ * volume (B.atom j) (fun y => bit (D.D (f (L x),g (M y))) * bit (D.P (L x,g (M y)))) := by
  have hc := cancel_small (B.atom_pos j) (fun y => g (M y))
    (C := fun y => bit (D.Q (f (L x),M y))) (fun _ => bounded_bit _)
    (fun k => bit (D.D (f (L x),k)) * bit (D.P (L x,k)))
    (fun _ => mul_nonneg (bounded_bit _).1 (bounded_bit _).1) ht hq (hl j)
  refine le_trans (le_of_eq (congrArg (volume (B.atom j)) (funext fun y => ?_))) hc
  simp only [Tables.signal,inverseCol,colSize,colTest,probeMass]
  ring
end V2

#print axioms V2.row_cancel
#print axioms V2.col_cancel
end
end RegularityTowerHeight
