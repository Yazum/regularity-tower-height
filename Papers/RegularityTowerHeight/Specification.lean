/- Dot P26-D01, assembled by Miki. Lean pilot by HG coordination and HG Lean. -/
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Finite graph convention of THEOREM.md. -/
set_option autoImplicit false
set_option warningAsError true

namespace RegularityTowerHeight
open Finset Finpartition
open scoped Classical
noncomputable section

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def Good (ε : ℝ) (s t : Finset (Fin n)) : Prop :=
  ∀ ⦃a⦄, a ⊆ s → ∀ ⦃b⦄, b ⊆ t → (#s : ℝ) * ε ≤ #a →
    (#t : ℝ) * ε ≤ #b →
    |(G.edgeDensity a b : ℝ) - (G.edgeDensity s t : ℝ)| ≤ ε

def Bad (ε : ℝ) (P : Finpartition (univ : Finset (Fin n))) :=
  P.parts.offDiag.filter fun (p : Finset (Fin n) × Finset (Fin n)) => ¬Good G ε p.1 p.2

def Valid (ε : ℝ) (M : ℕ) : Prop :=
  ∀ n : ℕ, ⌈ε⁻¹⌉₊ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    ∃ P : Finpartition (univ : Finset (Fin n)), P.IsEquipartition ∧
      ⌈ε⁻¹⌉₊ ≤ #P.parts ∧ #P.parts ≤ M ∧ #P.parts ≤ n ∧
      (#(Bad G ε P) : ℝ) ≤ (#P.parts : ℝ)^2 * ε

theorem bad_subset (ε : ℝ) (P : Finpartition (univ : Finset (Fin n))) :
    Bad G ε P ⊆ P.nonUniforms G ε := by
  intro p hp
  obtain ⟨hd, hbad⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hd, ?_⟩
  intro hu
  apply hbad
  intro a ha b hb sa sb
  exact (hu ha hb sa sb).le

theorem valid_exists {ε : ℝ} (he : 0 < ε) : ∃ M, Valid ε M := by
  refine ⟨SzemerediRegularity.bound ε ⌈ε⁻¹⌉₊, ?_⟩
  intro m hm H inst
  obtain ⟨P, hp, hl, hu, hr⟩ := szemeredi_regularity H he
    (show ⌈ε⁻¹⌉₊ ≤ Fintype.card (Fin m) by simpa using hm)
  refine ⟨P, hp, hl, hu, by simpa using P.card_parts_le_card, ?_⟩
  have hk : #P.parts * (#P.parts - 1) ≤ #P.parts ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hb := Finset.card_le_card (bad_subset H ε P)
  unfold Finpartition.IsUniform at hr
  refine le_trans (Nat.cast_le.mpr hb) (le_trans hr (mul_le_mul_of_nonneg_right ?_ he.le))
  exact_mod_cast hk

def tower : ℕ → ℕ
  | 0 => 1
  | h + 1 => 2 ^ tower h

/-- Height is the least h such that the bound tower h suffices. -/
def Height (ε : ℝ) (h : ℕ) : Prop :=
  Valid ε (tower h) ∧ ∀ j < h, ¬Valid ε (tower j)

/-- Scale-normalized formulation of the target. -/
def Candidate : Prop :=
  ∃ c C e : ℝ, 0 < c ∧ 0 < C ∧ 0 < e ∧ e < 1 / 2 ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ e →
      ∃ h : ℕ, Height ε h ∧
        c ≤ (h : ℝ) * ε^4 * Real.sqrt ε * Real.log (1 / ε) ∧
        (h : ℝ) * ε^4 * Real.sqrt ε * Real.log (1 / ε) ≤ C

#print axioms bad_subset
#print axioms valid_exists
#check Candidate
end
end RegularityTowerHeight
