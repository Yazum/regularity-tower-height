import Papers.RegularityTowerHeight.SplitLaw

/- §3.5. Transpose the cost on split laws, preserving even the two distinct thresholds. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
  {u v ε : ℝ} {W : X × Y → ℝ}

theorem Room.transpose (h : Room W u v ε μ ν) : Room (fun z => W z.swap) v u ε ν μ := by
  obtain ⟨c,hc,ht⟩ := h
  refine ⟨c,hc,fun y x hy hx => ?_⟩
  have he : volume (tensor y x) (fun z => W z.swap - c) =
      volume (tensor x y) (fun z => W z - c) := by
    rw [vol_product,vol_product,vol_comm]
    rfl
  rw [he,mul_comm (∑ j, y j)]
  exact ht x y hx hy

theorem loss_transpose (W : X × Y → ℝ) (u v ε : ℝ) (μ : X → ℝ) (ν : Y → ℝ) :
    loss (fun z => W z.swap) v u ε ν μ = loss W u v ε μ ν := by
  have he : Room (fun z => W z.swap) v u ε ν μ ↔ Room W u v ε μ ν :=
    ⟨fun h => h.transpose,fun h => h.transpose⟩
  rw [loss,loss,he]

theorem SplitLaw.cost_transpose (P : SplitLaw μ) (Q : SplitLaw ν) (W : X × Y → ℝ)
    (u v ε : ℝ) : Q.cost P (fun z => W z.swap) v u ε = P.cost Q W u v ε := by
  unfold cost expense
  simp_rw [loss_transpose]
  rw [vol_comm]

#print axioms Room.transpose
#print axioms SplitLaw.cost_transpose
end
end RegularityTowerHeight
