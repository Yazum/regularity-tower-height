import Papers.RegularityTowerHeight.Rooms
import Papers.RegularityTowerHeight.Aggregate

/- U4. Markov bound on the total weight of bad ordered pairs, including
coincident reports. The unnormalised form avoids dividing by tiny powers. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X] [Nonempty X]
    {L r : ℕ} {p : Ω → ℝ} {a : Ω → Fin L → ℝ} {δ ξ b B : ℝ}
    {C : ℕ → Cells X} {W : X × X → ℝ}

def pairLoss (C : ℕ → Cells X) (W : X × X → ℝ) (δ : ℝ) (d e : Fin L → ℝ)
    (z : X × X) :=
  loss W δ δ (δ/2) (posterior C d z.1) (posterior C e z.2)

variable (h : ∀ i, Ready W ξ (C i) (C (i+1))) (hw : Bounded W)
    (hξ : 0 ≤ ξ) (hs : ∀ z, W z.swap = W z)
    (ha : Shuffle p a r b B) (hb : 0 < b) (hδ : 0 < δ)

include h hw hξ hs ha hb hδ in
theorem fixed_loss (s t : Ω) :
    δ^6 * volume (uniform (X × X)) (pairLoss C W δ (a s) (a t)) ≤
      16 * δ^3 * ξ + 512 * δ^3 * deltaE C W L +
        64 * volume (uniform (X × X)) (diagonalCost C W δ b r (a s) (a t)) := by
  obtain ⟨M,hM,hq,hm⟩ := window_max (Ready.nested h) W L
  obtain ⟨R,hR,h0,ht⟩ := four_terms h hξ hs hM hm ha hb hδ s t
  let F := mainCost C M δ (a s)
  let G := mainCost C M δ (a t)
  let D := diagonalCost C W δ b r (a s) (a t)
  have hpos (s : Ω) (z : X × X) : 0 ≤ mainCost C M δ (a s) z :=
    mul_nonneg (by positivity)
      (dot_self_nonneg (posterior_law C (ha.slots hb s) z.1).pos _)
  have hd (z : X × X) : 0 ≤ D z := by
    have hz : Bounded (fun _ : X => (0:ℝ)) := fun _ => ⟨le_rfl,zero_le_one⟩
    exact (sq_nonneg _).trans (diagonal_sq (C := C) W ha hδ hb s t z hz hz
      (by simpa [volume] using hδ.le) (by simpa [volume] using hδ.le))
  have hu (z : X × X) :
      δ^6 * pairLoss C W δ (a s) (a t) z ≤
      8 * δ^3 * R z + 64 * (F z + G z.swap + D z) :=
    loss_charge (project_bounds (full C 0) W hw z) hδ (h0 z)
      (hpos s z) (hpos t z.swap) (hd z) (ht z)
  have hh := (unifLaw (X × X)).mono hu
  rw [vol_smul _ (pairLoss C W δ (a s) (a t)),vol_add,vol_smul _ R,
    vol_smul _ (fun z => F z + G z.swap + D z),vol_add,vol_add,vol_swap] at hh
  unfold F G D at hh
  rw [main_mean C M (ha.slots hb s),main_mean C M (ha.slots hb t)] at hh
  have h3 := pow_nonneg hδ.le 3
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_left hR h3,
    mul_le_mul_of_nonneg_left hq h3])

theorem mean₂_add (q : Ω → ℝ) (F G : Ω → Ω → ℝ) :
    mean₂ q (fun i j => F i j + G i j) = mean₂ q F + mean₂ q G := by
  simp only [mean₂,mul_add,sum_add_distrib]

include h hw hξ hs ha hb hδ in
theorem total_loss (hB : 0 ≤ B) :
    δ^6 * mean₂ p (fun s t => volume (uniform (X × X)) (pairLoss C W δ (a s) (a t))) ≤
      16 * δ^3 * ξ + 512 * δ^3 * deltaE C W L +
        524288 * δ^2 * B^2 * deltaE C W L := by
  have ht := mean₂_mono ha.pos (fixed_loss h hw hξ hs ha hb hδ)
  rw [mean₂_mul,mean₂_add,mean₂_const ha.law,mean₂_mul] at ht
  have he := diagonal_mean W (Ready.nested h) ha hδ hb hB
  exact ht.trans (by linarith only [he])

#print axioms fixed_loss
#print axioms total_loss
end
end RegularityTowerHeight
