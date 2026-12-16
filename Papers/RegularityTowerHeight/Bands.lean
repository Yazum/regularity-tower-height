import Papers.RegularityTowerHeight.Smoothing
import Mathlib.Tactic.FieldSimp

/- U2 for one hidden layer. The adaptive mass determines a second
dyadic index. A geometric sum then removes that index. -/
namespace RegularityTowerHeight
open Finset
noncomputable section

def level (b : ℝ) (j : ℕ) := b * 2^j

theorem level_pos {b : ℝ} (hb : 0 < b) (j : ℕ) : 0 < level b j := by
  unfold level
  positivity

theorem level_cap {b δ : ℝ} (hb : 0 < b) (j u : ℕ) :
    level b j * cap (δ/b) (j+u) = cap δ u := by
  unfold level cap
  rw [pow_add,div_pow,one_pow]
  field_simp

theorem dyadic_band {p δ : ℝ} (hp : 0 < p) (hd : p ≤ δ) :
    ∃ u : ℕ, p ≤ cap δ u ∧ cap δ u ≤ 2*p := by
  have hδ := hp.trans_le hd
  have hex : ∃ u, cap δ u < p := by
    obtain ⟨i,hi⟩ := exists_pow_lt_of_lt_one (div_pos hp hδ) (by norm_num : (1/2:ℝ) < 1)
    exact ⟨i,by unfold cap; rw [mul_comm]; exact (lt_div_iff₀ hδ).mp hi⟩
  have hs := Nat.find_spec hex
  cases h : Nat.find hex with
  | zero =>
    rw [h] at hs
    simp only [cap,pow_zero,mul_one] at hs
    exact (hd.not_gt hs).elim
  | succ u =>
    rw [h] at hs
    refine ⟨u,le_of_not_gt (Nat.find_min hex (show u < Nat.find hex by omega)),?_⟩
    unfold cap at hs ⊢
    rw [pow_succ] at hs
    linarith

theorem cap_decay {δ : ℝ} (hd : 0 < δ) (i u : ℕ) :
    cap δ u ≤ δ * (decay (i+u) i)^2 := by
  rw [cap,decay,Nat.add_sub_cancel_left,Nat.sub_eq_zero_of_le (Nat.le_add_right i u),
    add_zero,pow_right_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) u) hd.le

theorem two_bands {p q δ : ℝ} (hd : 0 < δ) {u v : ℕ}
    (hu : cap δ u ≤ 2*p) (hv : cap δ v ≤ 2*q) (i j : ℕ) :
    cap δ u * cap δ v ≤ (p+q)*δ*kernelWeight (i,j) (i+u,j+v) := by
  have ha := cap_pos hd u
  have hb := cap_pos hd v
  have h₁ : cap δ u * cap δ v ≤ (p+q)^2 := by
    nlinarith only [sq_nonneg (cap δ u - cap δ v),pow_le_pow_left₀
      (add_pos ha hb).le (add_le_add hu hv) 2]
  have h₂ : cap δ u * cap δ v ≤ δ^2 * kernelWeight (i,j) (i+u,j+v)^2 := by
    refine (mul_le_mul (cap_decay hd i u) (cap_decay hd j v) hb.le
      (ha.trans_le (cap_decay hd i u)).le).trans_eq ?_
    unfold kernelWeight
    dsimp
    ring
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by linarith) hd.le) (kernel_nonneg _ _))
  rw [mul_pow ((p+q)*δ), mul_pow (p+q), mul_assoc ((p+q)^2)]
  exact (sq _).le.trans (mul_le_mul h₁ h₂ (mul_pos ha hb).le (sq_nonneg _))

#print axioms dyadic_band
#print axioms two_bands
end
end RegularityTowerHeight
