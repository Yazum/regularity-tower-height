import Papers.RegularityTowerHeight.TenLift
import Papers.RegularityTowerHeight.DrawOrder

/- v2 §5.2. Pay for all diagonal classes when lifting a symmetric graph. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Shores
variable {n M : ℕ} {δ : ℝ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {P : Finpartition (univ : Finset (Fin n))} {D : Table n}

def graphBits (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) : Bool :=
  decide (G.Adj i j)

theorem graph_read : binary (graphBits G) = adjEntry G := by
  funext i j
  simp [binary,graphBits,bit,adjEntry]

theorem fair_of_good {s t : Finset (Fin n)} (hg : Good G δ s t) :
    fair (graphBits G) (equalParams δ) s t := by
  intro S hS T hT ha hb
  rw [← binary_full,← binary_full,graph_read,density_full,density_full]
  exact hg hS hT ((mul_comm _ δ).le.trans ha) ((mul_comm _ δ).le.trans hb)

theorem common_lift (he : 0 < δ) (he' : 2*δ ≤ 1)
    (hP : P.IsEquipartition) (hmin : ⌈δ⁻¹⌉₊ ≤ #P.parts) (hM : #P.parts ≤ M)
    (hbad : (#(Bad G δ P) : ℝ) ≤ (#P.parts : ℝ)^2 * δ)
    (hn : (M : ℝ) * (2/δ+1) ≤ n) (hc : Close D (adjEntry G) (graphCut δ M)) :
    Regular D (10*δ) P := by
  have hlo : (equalParams δ).lo = δ := by simp [Params.lo,equalParams]
  have hhi : (equalParams δ).hi = δ := by simp [Params.hi,equalParams]
  refine ⟨exceptions P G δ,?_,(exceptions_budget P G he hP hmin hbad).trans
    (by linarith), fun s hs t ht hex => ?_⟩
  · intro z h
    rw [mem_product]
    rcases mem_union.mp h with hd | hb
    · obtain ⟨h1,h2⟩ := mem_diag.mp hd
      exact ⟨h1, h2 ▸ h1⟩
    · obtain ⟨h1,h2,_⟩ := mem_offDiag.mp (mem_filter.mp hb).1
      exact ⟨h1,h2⟩
  · have hm := (Nat.ceil_pos.mpr (inv_pos.mpr he)).trans_le hmin
    have hx : 2*δ ≤ 10*δ := by linarith
    rw [← graph_read] at hc
    exact transfer_to (q := equalParams (10*δ)) (p := equalParams δ)
      (by rw [hlo]; exact he) (by rw [hhi]; exact he') hx hx hx
      hP hP hm hm hM hM (by rw [hlo]; exact hn) hc (by rw [hlo]; exact le_rfl)
      hs ht (fair_of_good (good_outside P G hs ht hex))
end V2

#print axioms V2.graph_read
#print axioms V2.fair_of_good
#print axioms V2.common_lift
end
end RegularityTowerHeight
