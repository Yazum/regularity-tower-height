import Papers.RegularityTowerHeight.VerticalChain
import Papers.RegularityTowerHeight.Doob

/- v2 §2.4. Maximal inequality relative to the initial common block mean. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] [DecidableEq X] {C : ℕ → Cells X}
    {W M : X × X → ℝ} {ξ : ℝ} {L : ℕ}

theorem vertical_max (h : ChainClean C W ξ) (hw : Bounded W)
    (hs : ∀ z, W z.swap = W z) (hL : 0 < L) :
    ∃ M : X × X → ℝ, (∀ z, 0 ≤ M z) ∧ squareAvg M ≤ 8*(ξ + rise C W L) ∧
      ∀ i ≤ L, ∀ z, |column (C i) W z - project (full C 0) W z| ≤ M z := by
  have hn (i : ℕ) : Finer (axes C (i+1)) (axes C i) :=
    (Finer.refl _).blocks (h.nested i)
  let F := fun z => column (C L) W z - project (full C 0) W z
  obtain ⟨M,h₀,hmax,hsq⟩ := finite_doob (axes C) hn F (L+1)
  have hd : squareAvg F = vertical (C L) W - index (full C 0) W :=
    index_diff ((points_finer _).blocks (finer_chain h.nested (Nat.zero_le _))) W
  have hb := common_gap hw hs (h.nested 0) (h.cut 0)
  have hi : vertical (C 1) W ≤ vertical (C L) W :=
    index_mono ((Finer.refl _).blocks (finer_chain h.nested hL)) W
  refine ⟨M,h₀,?_,?_⟩
  · unfold rise
    unfold full at hd
    linarith only [hd,hsq,hb,hi]
  intro i hlo z
  have hh := hmax i (Nat.lt_succ_of_le hlo) z
  have h₁ : Finer (axes C L) (axes C i) := finer_chain hn hlo
  have h₂ : Finer (axes C i) (full C 0) :=
    (points_finer _).blocks (finer_chain h.nested (Nat.zero_le _))
  change |project (axes C i) (fun y => project (axes C L) W y - project (full C 0) W y) z| ≤ _ at hh
  rw [project_sub,project_nested h₁,project_of_constant ((project_const _ W).finer h₂)] at hh
  exact hh
end V2

#print axioms V2.vertical_max
end
end RegularityTowerHeight
