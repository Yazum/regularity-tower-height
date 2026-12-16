import Papers.RegularityTowerHeight.TowerCutoff
import Papers.RegularityTowerHeight.ListCapacity

/- §3.5. The final label forces more classes than the literal cutoff. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X Z : Type*} [Fintype X] {μ : X → ℝ} {θ τ b : ℝ} {H : ℕ}

theorem Small.last_class (h : Small θ) (ht : θ ≤ τ) (hb : 0 < b)
    (P : SitePrediction μ Z) (L : X → Fin (widths θ H))
    (hm : event μ P.body = b)
    (hl : ∀ j, event μ (fun x => P.body x ∧ L x = j) ≤ b / widths θ H)
    (he : P.error L τ ≤ b/1000) :
    cutoff (widths θ H) < P.part.count := by
  have hx := P.final_size L (h.pos.le.trans ht) hb hm
    (by rw [Fintype.card_fin];exact hl) (e := 1/1000) (by linarith)
  rw [Fintype.card_fin] at hx
  apply Nat.cast_lt (α := ℝ) |>.mp
  refine ((Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_lt
    (h.cutoff_lt (h.width H))).trans_le (le_trans ?_ hx)
  exact mul_le_mul_of_nonneg_right (by linarith [h.pos]) (Nat.cast_nonneg _)

theorem height_from_cutoff (h : Small θ) {M : ℕ} (hm : cutoff (widths θ H) < M) :
    (H:ℝ) ≤ 2*lgStar M + 1 := by
  by_cases hi : 2 * lgStar M + 1 ≤ H
  · have hh := (lgStar_le_iff M _).mp le_rfl
    exact False.elim (hm.not_ge (hh.trans (h.cutoff_height hi)))
  exact_mod_cast (le_of_not_ge hi)

#print axioms Small.last_class
#print axioms height_from_cutoff
end
end RegularityTowerHeight
