import Papers.RegularityTowerHeight.ColumnAggregate
import Papers.RegularityTowerHeight.Reports

/- v2 §2.4. Markov at δ³/8 on ordered pairs. Only the scale, start and fine label are retained. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {L : ℕ} [NeZero L] {δ ξ : ℝ} {C : ℕ → Cells X} {W : X × X → ℝ}
    (h : ChainClean C W ξ) (hw : Bounded W) (hs : ∀ z, W z.swap = W z) (hδ : 0 < δ)

include h hw hs hδ in
theorem fixed_loss (s t : Draws L) :
    δ^6 * volume (uniform (X × X)) (pairLoss C W δ (cyclic s) (cyclic t)) ≤
      8 * δ^3 * ξ + 1024 * δ^3 * (ξ + rise C W L) +
        64 * volume (uniform (X × X)) (diagonalCost C W δ s t) := by
  obtain ⟨M,hM,hq,hm⟩ := vertical_max h hw hs (NeZero.pos L)
  obtain ⟨R,hR,h0,ht⟩ := four_terms (δ := δ) h hw hs hM (fun i hi => hm i hi.le) s t
  let F := mainCost C M δ (cyclic s)
  let G := mainCost C M δ (cyclic t)
  let D := diagonalCost C W δ s t
  have hpos (s : Draws L) (z : X × X) : 0 ≤ mainCost C M δ (cyclic s) z :=
    mul_nonneg (by positivity)
      (dot_self_nonneg (posterior_law C (cyclic_law s) z.1).pos _)
  have hd (z : X × X) : 0 ≤ D z := sq_nonneg _
  have hu (z : X × X) :
      δ^6 * pairLoss C W δ (cyclic s) (cyclic t) z ≤
      8 * δ^3 * R z + 64 * (F z + G z.swap + D z) :=
    loss_charge (project_bounds (full C 0) W hw z) hδ (h0 z)
      (hpos s z) (hpos t z.swap) (hd z) (ht z)
  have hh := (unifLaw (X × X)).mono hu
  rw [vol_smul _ (pairLoss C W δ (cyclic s) (cyclic t)),vol_add,vol_smul _ R,
    vol_smul _ (fun z => F z + G z.swap + D z),vol_add,vol_add,vol_swap] at hh
  unfold F G D at hh
  rw [main_mean C M (cyclic_law s),main_mean C M (cyclic_law t)] at hh
  have h3 := pow_nonneg hδ.le 3
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_left hR h3,
    mul_le_mul_of_nonneg_left hq h3])

include h hw hs hδ in
theorem column_loss (L : ℕ) [NeZero L] :
    δ^6 * mean₂ (uniform (Draws L)) (fun s t => volume (uniform (X × X))
      (pairLoss C W δ (cyclic s) (cyclic t))) ≤
      8 * δ^3 * ξ + 1024 * δ^3 * (ξ + rise C W L) +
        64 * (512*δ^2/((L:ℝ)*scales L)^2 * rise C W L) := by
  letI : NeZero (scales L) := ⟨Nat.succ_ne_zero _⟩
  have ht := mean₂_mono (uniform_nonneg (X := Draws L)) (fixed_loss h hw hs hδ)
  rw [mean₂_mul,mean₂_add,mean₂_const (unifLaw _),mean₂_mul] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (diagonal_mean h hδ) (by norm_num)))

include h hw hs hδ in
theorem report_bound (L : ℕ) [NeZero L] :
    ∃ (q : Reports (Draws L) C L → ℝ) (K : Reports (Draws L) C L → X → ℝ), Mixture q K ∧
      δ^6 * expense W δ δ (δ/2) q q K K ≤
        8 * δ^3 * ξ + 1024 * δ^3 * (ξ + rise C W L) +
          64 * (512*δ^2/((L:ℝ)*scales L)^2 * rise C W L) := by
  letI : NeZero (scales L) := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨q,K,hq,he⟩ := compress_reports h.nested (unifLaw (Draws L)) cyclic_law W δ
  exact ⟨q,K,hq,by rw [he]; exact column_loss h hw hs hδ L⟩
end V2

#print axioms V2.fixed_loss
#print axioms V2.column_loss
#print axioms V2.report_bound
end
end RegularityTowerHeight
