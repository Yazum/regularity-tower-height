import Papers.RegularityTowerHeight.Height
import Papers.RegularityTowerHeight.Blocks
import Mathlib.MeasureTheory.Integral.Prod

/- P26-D01 §78, Combined v2 (Miki). Rectangular kernels and balanced binary
matrices. Labels on the two shores are independent even for the same matrix. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores
universe i j

structure Params where
  u : ℝ
  v : ℝ
  b : ℝ
  ε : ℝ

def equalParams (δ : ℝ) : Params := ⟨δ,δ,δ,δ⟩
def Params.lo (p : Params) := min (min p.u p.v) (min p.b p.ε)
def Params.hi (p : Params) := max (max p.u p.v) (max p.b p.ε)
def Params.small (p : Params) (r : ℝ) :=
  0 < p.lo ∧ p.hi ≤ r ∧ p.hi * Real.log (1 / p.lo)^2 ≤ r
def Params.rate (p : Params) := 1 / (p.b * p.ε^2 * max p.u p.v)

theorem equal_rate (δ : ℝ) : (equalParams δ).rate = 1 / δ^4 := by
  simp only [Params.rate,equalParams,max_self]
  congr 1
  ring

variable {X : Type i} {Y : Type j} [MeasurableSpace X] [MeasurableSpace Y]

structure Partition (X : Type i) [MeasurableSpace X] (m : ℕ) where
  cell : Fin m → Set X
  measurable : ∀ l, MeasurableSet (cell l)
  cover : ∀ x, ∃! l, x ∈ cell l

variable (μ : Measure X) (ν : Measure Y) (W : X × Y → ℝ)
def density (A : Set X) (B : Set Y) :=
  (∫ z in A ×ˢ B, W z ∂(μ.prod ν)) / (μ.real A * ν.real B)

def OK (p : Params) (A : Set X) (B : Set Y) :=
  ∀ S ⊆ A, MeasurableSet S → ∀ T ⊆ B, MeasurableSet T →
    p.u * μ.real A ≤ μ.real S → p.v * ν.real B ≤ ν.real T →
      |density μ ν W S T - density μ ν W A B| ≤ p.ε

def weight (p : Params) {m n : ℕ} (P : Partition X m) (Q : Partition Y n) :=
  ∑ l, ∑ k, if OK μ ν W p (P.cell l) (Q.cell k) then 0 else
    μ.real (P.cell l) * ν.real (Q.cell k)

def Universal (p : Params) (M : ℕ) : Prop :=
  ∀ (A : Type i) (B : Type j) [MeasurableSpace A] [MeasurableSpace B]
    (α : Measure A) (β : Measure B) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (w : A × B → ℝ), Measurable w → (∀ z, 0 ≤ w z ∧ w z ≤ 1) →
    ∃ m ≤ M, ∃ n ≤ M, ∃ (P : Partition A m) (Q : Partition B n),
      weight α β w p P Q ≤ p.b

variable {n : ℕ}
def edgeMean (G : Fin n → Fin n → Bool) (A B : Finset (Fin n)) : ℝ :=
  (∑ x ∈ A, ∑ y ∈ B, if G x y then (1:ℝ) else 0) / (A.card * (B.card:ℝ))

def fair (G : Fin n → Fin n → Bool) (p : Params) (A B : Finset (Fin n)) :=
  ∀ S ⊆ A, ∀ T ⊆ B, p.u * A.card ≤ S.card → p.v * B.card ≤ T.card →
    |edgeMean G S T - edgeMean G A B| ≤ p.ε

def failures (G : Fin n → Fin n → Bool) (p : Params) (P Q : Finpartition
    (univ : Finset (Fin n))) :=
  (P.parts ×ˢ Q.parts).filter fun z => ¬fair G p z.1 z.2

def countOK (G : Fin n → Fin n → Bool) (p : Params) (P Q : Finpartition
    (univ : Finset (Fin n))) :=
  ((failures G p P Q).card : ℝ) ≤ p.b * P.parts.card * Q.parts.card

def massOK (G : Fin n → Fin n → Bool) (p : Params) (P Q : Finpartition
    (univ : Finset (Fin n))) :=
  ∑ z ∈ failures G p P Q, mass z.1 * mass z.2 ≤ p.b

def Balanced (same weighted : Bool) (p : Params) (M : ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, ∀ G : Fin n → Fin n → Bool,
    ∃ P Q : Finpartition (univ : Finset (Fin n)), P.IsEquipartition ∧ Q.IsEquipartition ∧
      ⌈p.b⁻¹⌉₊ ≤ P.parts.card ∧ ⌈p.b⁻¹⌉₊ ≤ Q.parts.card ∧
      P.parts.card ≤ M ∧ Q.parts.card ≤ M ∧
      (same = true → P.parts.card = Q.parts.card) ∧
      (if weighted then massOK G p P Q else countOK G p P Q)

def Optimal (V : Params → ℕ → Prop) :=
  ∃ c C r : ℝ, 0 < c ∧ 0 < C ∧ 0 < r ∧
    ∀ p : Params, p.small r → ∃ M, V p M ∧ (∀ k, V p k → M ≤ k) ∧
      c * p.rate ≤ (lgStar M : ℝ) ∧ (lgStar M : ℝ) ≤ C * p.rate

def Target : Prop := Optimal Universal.{i,j} ∧ ∀ same weighted, Optimal (Balanced same weighted)

theorem balanced_relax {weighted : Bool} {p : Params} {M : ℕ}
    (h : Balanced true weighted p M) (s : Bool) : Balanced s weighted p M := by
  obtain ⟨N,h⟩ := h
  refine ⟨N,fun n hn G => ?_⟩
  obtain ⟨P,Q,hP,hQ,lp,lq,up,uq,e,a⟩ := h n hn G
  exact ⟨P,Q,hP,hQ,lp,lq,up,uq,fun _ => e rfl,a⟩

end Shores

#check Shores.Target
#print axioms Shores.equal_rate
#print axioms Shores.balanced_relax
end
end RegularityTowerHeight
