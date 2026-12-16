import Papers.RegularityTowerHeight.CommonApprox
import Papers.RegularityTowerHeight.ModelRegular
import Papers.RegularityTowerHeight.Charge
import Papers.RegularityTowerHeight.HiddenColumn
import Papers.RegularityTowerHeight.ShoreWeightedUpper

/- v2 §§1.4, 2.4 and 5.1. Lift the finite hidden-level proof at a uniform class budget. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {W : X × X → ℝ} {k m : ℕ} {δ : ℝ}

theorem common_construction (hμ : Divisible μ) (h : Kernel W)
    (hs : ∀ z, W z.swap = W z) (hδ : 0 < δ) (hl : δ ≤ 1)
    (hm : 0 < m) (hk : 10 * (k:ℝ) ≤ δ * m)
    (hall : ∀ {Y : Type} [Fintype Y] [Nonempty Y] {D : Y × Y → ℝ},
      Bounded D → (∀ z, D z.swap = D z) → Mixed D δ k) :
    ∃ P : Partition X m, (∀ i, μ.real (P.cell i) = 1/m) ∧
      fracWeight μ μ W (equalParams (2*δ)) P P ≤ 2*δ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hξ : 0 < cutSize m δ := by unfold cutSize; positivity
  obtain ⟨N,hN,π,D,hπ,hu,hD,hD',hc⟩ := approximate_common hμ h hs hξ
  obtain ⟨J,hJ,p,K,hk',hp,hcost⟩ := hall hD hD'
  obtain ⟨E,hE⟩ := realize hμ hπ hp.law hp.kernel hm
    (fun i => (hp.marginal i).trans (hu i).symm)
  let e := (Fintype.equivFinOfCardEq (colour_count hp.law m)).symm
  refine ⟨E.cells e,E.cells_mass e,(h.frac_weight hμ hμ _ _).trans ?_⟩
  have ha (s : Pure m p) : Models μ π m {x | E.key x = .inl s} (K s.1) :=
    ⟨E.visible _,E.equal _,hE s⟩
  refine charge hp.law hp.law E E e e (fun i j => Room D δ δ (δ/2) (K i) (K j))
    ?_ hcost hm hk' hk' hk
  intro s t hr
  have hr' := room_regular (hp.kernel _) (hp.kernel _) hl hl (ε := δ) hr
  have ho := model_regular hm hπ hπ hD (ha s) (ha t) hδ hδ hr' δ
  exact close_regular hm hδ hl hc (ha s).1 (ha t).1 (ha s).2.1.ge (ha t).2.1.ge
    le_rfl le_rfl ho (show δ ≤ 2*δ by linarith) (show δ ≤ 2*δ by linarith)
    (show δ + δ/50 ≤ 2*δ by linarith)
end Measured
end V2

#print axioms V2.Measured.common_construction
end
end RegularityTowerHeight
