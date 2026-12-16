import Papers.RegularityTowerHeight.CyclicInterval

/- v2 (2.4). Exact mass-weighted distribution, and the product of two independent draws. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {L : ℕ} [NeZero L]

theorem exposure (i : Fin L) (f : Fin (scales L) → ℝ) :
    volume (uniform (Draws L)) (fun w => cyclic w i * f w.1) =
      (1/((L:ℝ)*scales L)) * ∑ j, f j := by
  unfold volume uniform
  rw [← mul_sum,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  push_cast
  simp_rw [← sum_mul,cyclic_start,one_mul]
  rw [one_div,mul_comm (L:ℝ)]

theorem pair_exposure (i : Fin L) (F : Grid (scales L) (scales L) → ℝ) :
    mean₂ (uniform (Draws L)) (fun w z =>
      cyclic w i * cyclic z i * F (w.1,z.1)) =
    (1/((L:ℝ)*scales L))^2 * ∑ p, F p := by
  let c := 1/((L:ℝ)*scales L)
  have he (w : Draws L) :
      volume (uniform (Draws L)) (fun z => cyclic w i * cyclic z i * F (w.1,z.1)) =
      cyclic w i * (c * ∑ k, F (w.1,k)) := by
    simp only [mul_assoc]
    rw [vol_smul,exposure i (fun k => F (w.1,k))]
  change volume (uniform (Draws L)) (fun w => volume (uniform (Draws L))
    (fun z => cyclic w i * cyclic z i * F (w.1,z.1))) = _
  simp_rw [he]
  rw [exposure i (fun j => c * ∑ k, F (j,k)),← mul_sum,Fintype.sum_prod_type]
  unfold c
  ring

theorem slot_inj {a b : ℕ} (h : 1/(2:ℝ)^a = 1/2^b) : a = b := by
  rw [one_div,one_div,inv_inj] at h
  exact (pow_right_strictMono₀ (show (1:ℝ)<2 by norm_num)).injective h

theorem charge_eq (w : Draws L) (i : Fin L) (j : Fin (scales L)) :
    (if cyclic w i = 1/2^j.val then cyclic w i else 0) =
      cyclic w i * (if w.1 = j then 1 else 0) := by
  rcases cyclic_values w i with h | h
  · simp [h]
  by_cases hj : w.1 = j
  · simp [h,hj]
  have hh : 1/(2:ℝ)^w.1.val ≠ 1/2^j.val := fun e => hj (Fin.ext (slot_inj e))
  rw [h,if_neg hh,if_neg hj,mul_zero]

theorem weights (i : Fin L) (j : Fin (scales L)) :
    volume (uniform (Draws L)) (fun w =>
      if cyclic w i = 1/2^j.val then cyclic w i else 0) = 1/((L:ℝ)*scales L) := by
  simp_rw [charge_eq]
  rw [exposure i (fun k => if k = j then 1 else 0)]
  simp
end V2

#print axioms V2.exposure
#print axioms V2.pair_exposure
#print axioms V2.weights
end
end RegularityTowerHeight
