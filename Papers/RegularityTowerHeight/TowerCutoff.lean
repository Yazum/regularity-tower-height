import Papers.RegularityTowerHeight.LabelGrowth

/- §3.5, eq:tower and §5.2. The literal integer cutoff and its tower height. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open Real
variable {θ : ℝ} {n : ℕ}

def cutoff (n : ℕ) := ⌊(n:ℝ) ^ (2/3:ℝ)⌋₊

theorem fractional_cube (n : ℕ) : ((n:ℝ) ^ (2/3:ℝ))^3 = (n:ℝ)^2 := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),show (2/3:ℝ)*(3:ℕ) = (2:ℕ) by norm_num,
    Real.rpow_natCast]

theorem Small.next_square (h : Small θ) (hn : 1 ≤ θ^1000*n) :
    n^2 ≤ nextSize θ n := by
  have he := Real.pow_div_factorial_le_exp (θ^300*n)
    (mul_nonneg (pow_nonneg h.pos.le _) (Nat.cast_nonneg n)) 3
  rw [show ((Nat.factorial 3:ℕ):ℝ) = 6 by norm_num [Nat.factorial]] at he
  apply Nat.le_floor
  rw [Nat.cast_pow]
  have hh := mul_le_mul_of_nonneg_right (h.lower hn) (sq_nonneg (n:ℝ))
  exact le_trans (by linarith only [hh,sq_nonneg (n:ℝ)]) he

theorem Small.cutoff_lt (h : Small θ) (hn : 1 ≤ θ^1000*n) :
    (n:ℝ) ^ (2/3:ℝ) < θ / 2 * n := by
  have ht := h.pos
  have hx := (h.lower hn).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one ht.le h.one (by decide : 4 ≤ 900)) (Nat.cast_nonneg n))
  have hh := mul_le_mul_of_nonneg_right h.le
    (mul_nonneg (pow_nonneg ht.le 3) (Nat.cast_nonneg (α := ℝ) n))
  have hl : 8 < θ^3*n := by linarith only [hh,hx]
  have hp : 0 < (n:ℝ) := by linarith only [(h.thick hn).2]
  by_contra! he
  have hu := pow_le_pow_left₀ (by positivity) he 3
  rw [fractional_cube] at hu
  linarith only [hu,mul_lt_mul_of_pos_right hl (pow_pos hp 2)]

theorem Small.cutoff_height (h : Small θ) {i H : ℕ} (hi : 2*i+1 ≤ H) :
    tower i ≤ cutoff (widths θ H) := by
  have hg := h.next_square (h.width (2*i))
  have hn : (widths θ (2*i))^2 ≤ widths θ H := hg.trans (h.mono hi)
  have hh := Nat.cast_le (α := ℝ) |>.mpr hn
  rw [Nat.cast_pow] at hh
  apply Nat.le_floor
  refine (Nat.cast_le.mpr (h.tower_width i)).trans ?_
  have hp : 1 ≤ (widths θ (2*i):ℝ) := by linarith only [(h.thick (h.width (2*i))).2]
  by_contra! he
  have hu := pow_lt_pow_left₀ he (by positivity) (by decide : (3:ℕ) ≠ 0)
  rw [fractional_cube] at hu
  have hc := pow_le_pow_left₀ (sq_nonneg _) hh 2
  linarith only [hu,hc,pow_le_pow_right₀ hp (by decide : 3 ≤ 4)]

#print axioms Small.next_square
#print axioms Small.cutoff_lt
#print axioms Small.cutoff_height
end
end RegularityTowerHeight
