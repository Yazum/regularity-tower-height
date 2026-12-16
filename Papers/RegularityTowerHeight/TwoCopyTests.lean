import Papers.RegularityTowerHeight.PartialPerm

/- v2 Lemma 3.1. Pass from finitely many independent matching tests to all pairs of subcouplings. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] {μ : X × X → ℝ} {ν : Y × Y → ℝ} {b : ℝ}

theorem Subcoupling.abs_le (h : Subcoupling μ) (g : X × X → ℝ)
    (ht : ∀ f : Matchings X, |volume (partialLaw f.val) g| ≤ b) : |volume μ g| ≤ b := by
  obtain ⟨p,hp,he⟩ := h.decompose
  have hu : volume p (fun σ => volume (partialLaw (restrictPerm σ)) g) = volume μ g := by
    unfold volume
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => by rw [← sum_mul];exact congrArg (· * g z) (he z)
  rw [← hu,_root_.abs_le]
  constructor
  · exact (hp.const (-b)).symm.trans_le (hp.mono fun σ =>
      (_root_.abs_le.mp (ht ⟨restrictPerm σ,partial_valid σ⟩)).1)
  exact (hp.mono fun σ => (_root_.abs_le.mp
    (ht ⟨restrictPerm σ,partial_valid σ⟩)).2).trans_eq (hp.const b)

theorem two_copy_tests (hm : Subcoupling μ) (hn : Subcoupling ν)
    (D : (X × X) × (Y × Y) → ℝ)
    (h : ∀ f : Matchings X, ∀ g : Matchings Y,
      |volume (tensor (partialLaw f.val) (partialLaw g.val)) D| ≤ b) :
    |volume (tensor μ ν) D| ≤ b := by
  rw [vol_product]
  refine hm.abs_le _ fun f => ?_
  rw [vol_comm]
  refine hn.abs_le _ fun g => ?_
  rw [vol_comm]
  simpa only [vol_product] using h f g
end V2

#print axioms V2.Subcoupling.abs_le
#print axioms V2.two_copy_tests
end
end RegularityTowerHeight
