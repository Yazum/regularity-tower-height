import Papers.RegularityTowerHeight.World
import Papers.RegularityTowerHeight.ListCapacity
import Papers.RegularityTowerHeight.TowerCutoff

/- v2 (3.1). The last label in the full data space forces more than the cutoff number of classes. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open DataSpace
variable {θ a b ε α : ℝ} {H ℓ : ℕ} {J : Type}
    [Fintype J] [DecidableEq J] [NeZero ℓ] [NeZero (siteCount θ)]
    [∀ i, NeZero (widths θ i)]
    (P Q : SplitLaw (uniform (World θ H ℓ J)))
    (g : P.Label → Fin (siteCount θ)) (k : Q.Label → Fin (siteCount θ))

theorem label_mass (i : Fin (H+1)) (t : Alphabet θ i.val) :
    event (uniform (World θ H ℓ J)) (fun x => body x ∧ label i x = t) =
      (2/3:ℝ) / Fintype.card (Alphabet θ i.val) := by
  have h := independent_at (A := fun j : Fin (H+1) => Alphabet θ j.val)
    i (fun x : World θ H ℓ J => flag (body x)) (fun a => flag (a = t)) (fun _ _ => rfl)
  have hb : event (uniform (World θ H ℓ J)) body = 2/3 := body_mass
  rw [event] at hb
  rw [hb] at h
  simp only [event,flag_and,label]
  refine h.trans ?_
  simp [volume,flag,uniform,div_eq_mul_inv]

theorem last_count (h : Small θ) (ha : θ ≤ a)
    (he : (predict P g (1/10000)).error (label (Fin.last H)) (10^4*a) ≤ 2/3*(1/100)) :
    cutoff (widths θ H) < P.count := by
  have ha' := h.pos.trans_le ha
  have hc := (predict P g (1/10000)).final_size (label (Fin.last H))
    (τ := 10^4*a) (e := 1/100) (b := 2/3) (by positivity) (by norm_num) body_mass
    (fun t => (label_mass (Fin.last H) t).le) (by rw [mul_comm (1/100 : ℝ)];exact he)
  change (1-1/100)*(10^4*a)*(Fintype.card (Fin (widths θ H)):ℝ) ≤ P.count at hc
  rw [Fintype.card_fin] at hc
  have hu := h.cutoff_lt (h.width H)
  have hz := Nat.floor_le (show 0 ≤ (widths θ H:ℝ) ^ (2/3:ℝ) by positivity)
  apply Nat.cast_lt (α := ℝ) |>.mp
  unfold cutoff
  linarith only [hc,hu,hz,mul_le_mul_of_nonneg_right
    (show θ/2 ≤ (1-1/100)*(10^4*a) by linarith only [ha,h.pos])
      (Nat.cast_nonneg (α := ℝ) (widths θ H))]
end V2

#print axioms V2.label_mass
#print axioms V2.last_count
end
end RegularityTowerHeight
