import Papers.RegularityTowerHeight.RoundingCost

/- Upper bound. The same number N of windows already more than pays for
the initial polynomial parameters. Constants are chosen for convenience. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {δ : ℝ} {N L : ℕ}

theorem choose_windows (hδ : 0 < δ) (h1 : δ ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ 8388608 ≤ δ^4 * N ∧ δ^4 * N ≤ 8388609 ∧
      1/(N:ℝ) ≤ δ^4/8388608 := by
  let N := ⌈8388608 / δ^4⌉₊
  have hn : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hl : 8388608 ≤ δ^4 * (N:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  refine ⟨N,hn,hl,?_,?_⟩
  · have ht : (N:ℝ) < 8388608/δ^4 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hu := mul_lt_mul_of_pos_left ht (by positivity : 0 < δ^4)
    rw [mul_add,mul_div_cancel₀ _ (by positivity : δ^4 ≠ 0),mul_one] at hu
    linarith only [hu,pow_le_one₀ hδ.le h1 (n := 4)]
  · rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact hl

theorem base_bounds (hδ : 0 < δ) (h1 : δ ≤ 1) (hN : 8388608 ≤ δ^4 * (N:ℝ))
    (hl : 12 ≤ Real.log (1/δ)) (hL : (L:ℝ) * Real.sqrt δ * Real.log (1/δ) ≤ 24) :
    5 ≤ tower N ∧ L ≤ tower N ∧ 1000 ≤ δ^3 * tower N ∧
      bins (δ^5) ≤ tower (N+4) ∧ steps (δ^5) ≤ tower (N+4) := by
  have hT := tower_top N
  have hn := hN.trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
    (tower_lower N).le) (by positivity))
  have h5 : 5 ≤ tower N := by
    have h : (5:ℝ) ≤ tower N := by
      linarith only [hn,mul_le_of_le_one_left hT.le (pow_le_one₀ hδ.le h1 (n := 4))]
    exact_mod_cast h
  have hc := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hδ.le h1 (by decide : 3 ≤ 4)) hT.le
  have hh : 1000 ≤ δ^3 * tower N := by linarith only [hn,hc]
  have hi : δ^4 ≤ δ := by
    simpa using pow_le_pow_of_le_one hδ.le h1 (by decide : 1 ≤ 4)
  have hL' : L ≤ tower N := by
    have hs : δ ≤ Real.sqrt δ := by
      have hs' := Real.sq_sqrt hδ.le
      nlinarith [Real.sqrt_nonneg δ]
    have h0 := mul_le_mul_of_nonneg_left (hi.trans hs) (Nat.cast_nonneg (α := ℝ) L)
    have ht := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (L:ℝ)*Real.sqrt δ)
    have hk : (L:ℝ) * δ^4 ≤ (tower N:ℝ) * δ^4 := by linarith only [hn,h0,ht,hL]
    exact Nat.cast_le.mp (le_of_mul_le_mul_right hk (by positivity))
  have h4 : (δ^4)⁻¹ ≤ (tower N:ℝ) := by
    rw [← one_div,div_le_iff₀ (by positivity)]
    linarith only [hn]
  have h2 : δ⁻¹ ≤ (tower N:ℝ) := by
    refine le_trans ?_ h4
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hi
  have hu : (δ^5)⁻¹ ≤ (tower (N+2):ℝ) := by
    rw [pow_succ,mul_inv]
    refine (mul_le_mul h4 h2 (by positivity) hT.le).trans ?_
    have hk : (tower N:ℝ)^2 ≤ (tower N:ℝ)^3 := by
      rw [pow_succ];exact le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast (by omega : 1 ≤ tower N))
    linarith only [hk,tower_cube h5,sq_nonneg (tower N:ℝ)]
  exact ⟨h5,hL',hh,refinement_cap (by positivity) (h5.trans (tower_mono (by omega))) hu⟩

#print axioms choose_windows
#print axioms base_bounds
end
end RegularityTowerHeight
