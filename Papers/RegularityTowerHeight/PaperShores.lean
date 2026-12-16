import Papers.RegularityTowerHeight.ShoreKernel
import Papers.RegularityTowerHeight.Cells
import Mathlib.MeasureTheory.Constructions.UnitInterval

/- 2026-12-17, five-section draft. Theorem 1.2, §§1.1 and 1.4. The kernel
uses a fresh uniform coordinate per side. Null labels can be ignored, since
they have cost zero and the class bound is an upper bound. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores

open scoped unitInterval
universe i j

def FiniteBound (p : Params) (M : ℕ) : Prop :=
  ∀ n ≥ ⌈p.b⁻¹⌉₊, ∀ G : Fin n → Fin n → Bool,
    ∃ P Q : Cells (Fin n), P.IsEquipartition ∧ Q.IsEquipartition ∧
      P.parts.card = Q.parts.card ∧ ⌈p.b⁻¹⌉₊ ≤ P.parts.card ∧
      P.parts.card ≤ min M n ∧ countOK G p P Q

theorem finite_of_large {p : Params} {M : ℕ} (hu : 0 < p.u) (hv : 0 < p.v) (he : 0 < p.ε)
    (hb : 0 < p.b)
    (h : ∀ n ≥ M, ∀ G : Fin n → Fin n → Bool,
      ∃ P Q : Cells (Fin n), P.IsEquipartition ∧ Q.IsEquipartition ∧
        P.parts.card = Q.parts.card ∧ ⌈p.b⁻¹⌉₊ ≤ P.parts.card ∧
        P.parts.card ≤ M ∧ countOK G p P Q) :
    FiniteBound p M := by
  intro n hn G
  rcases le_total M n with hs | hs
  · obtain ⟨P,Q,hP,hQ,hc,hmin,hmax,hb'⟩ := h n hs G
    exact ⟨P,Q,hP,hQ,hc,hmin,le_min hmax (card_bound P),hb'⟩
  refine ⟨⊥,⊥,Finpartition.bot_isEquipartition _,Finpartition.bot_isEquipartition _,rfl,?_,?_,?_⟩
  · simpa only [Finpartition.card_bot,card_univ,Fintype.card_fin] using hn
  · simp only [Finpartition.card_bot,card_univ,Fintype.card_fin,le_min_iff]
    exact ⟨hs,le_rfl⟩
  · have hempty : failures G p ⊥ ⊥ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨ha,hb'⟩ := mem_product.mp (mem_filter.mp hz).1
      rw [Finpartition.parts_bot] at ha hb'
      obtain ⟨x,_,hx⟩ := mem_map.mp ha
      obtain ⟨y,_,hy⟩ := mem_map.mp hb'
      apply (mem_filter.mp hz).2
      rw [← hx,← hy]
      change fair G p {x} {y}
      intro S hS T hT a b
      simp only [card_singleton,Nat.cast_one,mul_one] at a b
      obtain rfl | rfl := subset_singleton_iff.mp hS
      · simp [hu.not_ge] at a
      obtain rfl | rfl := subset_singleton_iff.mp hT
      · simp [hv.not_ge] at b
      simpa using he.le
    unfold countOK
    rw [hempty,card_empty,Nat.cast_zero]
    positivity

variable {X : Type i} {Y : Type j} [MeasurableSpace X] [MeasurableSpace Y]

def Test (f : X → ℝ) := Measurable f ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1

def fracOK (μ : Measure X) (ν : Measure Y) (W : X × Y → ℝ)
    (p : Params) (A : Set X) (B : Set Y) :=
  ∀ f g, Test f → Test g →
    p.u * μ.real A ≤ ∫ x in A, f x ∂μ → p.v * ν.real B ≤ ∫ y in B, g y ∂ν →
    |edges μ ν (fun z => W z * (f z.1 * g z.2)) A B /
      ((∫ x in A, f x ∂μ) * ∫ y in B, g y ∂ν) - density μ ν W A B| ≤ p.ε

def fracWeight (μ : Measure X) (ν : Measure Y) (W : X × Y → ℝ)
    (p : Params) {r s : ℕ} (P : Partition X r) (Q : Partition Y s) :=
  ∑ l, ∑ k, if fracOK μ ν W p (P.cell l) (Q.cell k) then 0 else
    μ.real (P.cell l) * ν.real (Q.cell k)

def enlarged (μ : Measure X) := μ.prod (MeasureTheory.volume : Measure I)
def ignoreAux (W : X × Y → ℝ) (z : (X × I) × (Y × I)) := W (z.1.1,z.2.1)

def KernelBound (p : Params) (M : ℕ) : Prop :=
  ∀ (A : Type i) (B : Type j) [MeasurableSpace A] [MeasurableSpace B]
    (α : Measure A) (β : Measure B) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (w : A × B → ℝ), Kernel w →
      ∃ m ≤ M, ∃ n ≤ M, ∃ (P : Partition (A × I) m) (Q : Partition (B × I) n),
        fracWeight (enlarged α) (enlarged β) (ignoreAux w) p P Q ≤ p.b

def Independent : Prop := Optimal FiniteBound ∧ Optimal KernelBound.{i,j}

end Shores

#check Shores.Independent
#print axioms Shores.finite_of_large
end
end RegularityTowerHeight
