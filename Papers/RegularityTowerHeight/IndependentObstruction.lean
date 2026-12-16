import Papers.RegularityTowerHeight.ResidueBudget
import Papers.RegularityTowerHeight.TwoSided
import Papers.RegularityTowerHeight.ResetScale

/- v2 §3.5. Existence of the finite type obstruction at the prescribed depth, without table or partition assumptions. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Shores
structure Obstruction (a b ε : ℝ) (M : ℕ) where
  X : Type
  [finite : Fintype X]
  [nonempty : Nonempty X]
  W : X × X → ℝ
  bounded : Bounded W
  forces : Forces (uniform X) (uniform X) W ⟨a,a,b,ε⟩ M

attribute [instance] Obstruction.finite Obstruction.nonempty

variable {θ a b ε : ℝ}

/-- The split laws allow arbitrary auxiliary randomization at both ends. -/
theorem independent_obstruction (h : Tiny θ a b ε) :
    Nonempty (Obstruction a b ε (cutoff (widths θ (depth a b ε)))) := by
  haveI : NeZero (siteCount θ) := ⟨h.small.site_budget.pos.ne'⟩
  haveI : ∀ i, NeZero (widths θ i) := fun i => ⟨(h.small.width_pos i).ne'⟩
  haveI : NeZero (regions b) := ⟨(regions_valid h.small h.bad h.bad').1.ne'⟩
  obtain ⟨A,D,hdata⟩ := h.residue_data
  obtain ⟨ℓ,hℓ,hword,⟨T⟩⟩ := h.words
  haveI : NeZero ℓ := ⟨hℓ.ne'⟩
  have hh : 8*(a+6*b) ≤ 1/100000 := by linarith only [h.size',h.bad']
  exact ⟨{ X := World θ (depth a b ε) ℓ (Fin (depth a b ε))
           W := twoSided A D T ε
           bounded := two_bounded A D T
           forces := two_forces A D T hdata hword hh }⟩
end V2

#print axioms V2.independent_obstruction
end
end RegularityTowerHeight
