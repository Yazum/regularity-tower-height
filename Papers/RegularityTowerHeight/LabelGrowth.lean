import Papers.RegularityTowerHeight.Height

/- §3, eq:growth and eq:tower. Two successive label steps add at least one binary tower level. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open Real

def nextSize (θ : ℝ) (n : ℕ) := ⌊exp (θ^300*n)⌋₊

def widths (θ : ℝ) : ℕ → ℕ
  | 0 => ⌈1/θ^1000⌉₊
  | i+1 => nextSize θ (widths θ i)

variable {θ : ℝ} {n : ℕ}

structure Small (θ : ℝ) : Prop where
  pos : 0 < θ
  le : θ ≤ 1/8

theorem Small.one (h : Small θ) : θ ≤ 1 := h.le.trans (by norm_num)

theorem Small.lower (h : Small θ) (hn : 1 ≤ θ^1000*n) : 8 ≤ θ^900*n := by
  have ht := h.pos
  have h8 : 8*θ^100 ≤ 1 := by
    have hx := pow_le_pow_of_le_one ht.le h.one (show 1 ≤ 100 by decide)
    rw [pow_one] at hx
    linarith only [hx,h.le]
  have hy := mul_le_mul_of_nonneg_right h8 (mul_nonneg (pow_nonneg ht.le 900) (Nat.cast_nonneg (α := ℝ) n))
  linarith only [hn,hy]

theorem Small.thick (h : Small θ) (hn : 1 ≤ θ^1000*n) :
    8 ≤ θ^300*n ∧ (8:ℝ) ≤ n := by
  have h1 := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one h.pos.le h.one (by decide : 300 ≤ 900)) (Nat.cast_nonneg n)
  have h2 := mul_le_of_le_one_left (Nat.cast_nonneg n) (pow_le_one₀ h.pos.le h.one (n := 300))
  exact ⟨(h.lower hn).trans h1,(h.lower hn).trans (h1.trans h2)⟩

theorem Small.next (h : Small θ) (hn : 1 ≤ θ^1000*n) :
    2*(n:ℝ) ≤ θ^300 * nextSize θ n := by
  have ht := h.pos
  have he := Real.pow_div_factorial_le_exp (θ^300*n)
    (mul_nonneg (pow_nonneg ht.le _) (Nat.cast_nonneg n)) 2
  rw [show ((Nat.factorial 2:ℕ):ℝ) = 2 by norm_num [Nat.factorial]] at he
  have hf : exp (θ^300*n) < nextSize θ n + (1:ℝ) := Nat.lt_floor_add_one _
  have hx := mul_le_mul_of_nonneg_left (he.trans hf.le) (pow_nonneg ht.le 300)
  have hy := mul_le_mul_of_nonneg_right (h.lower hn) (Nat.cast_nonneg n)
  linarith only [hx,hy,(h.thick hn).2,pow_le_one₀ ht.le h.one (n := 300)]

theorem Small.increase (h : Small θ) (hn : 1 ≤ θ^1000*n) : n ≤ nextSize θ n := by
  have hx := (h.next hn).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ h.pos.le h.one))
  exact_mod_cast (show (n:ℝ) ≤ nextSize θ n by linarith)

theorem Small.width (h : Small θ) (i : ℕ) : 1 ≤ θ^1000*widths θ i := by
  induction i with
  | zero =>
    rw [widths,mul_comm,← div_le_iff₀ (pow_pos h.pos _)]
    exact Nat.le_ceil _
  | succ i ih =>
    rw [widths]
    exact ih.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.increase ih))
      (pow_nonneg h.pos.le _))

theorem Small.mono (h : Small θ) : Monotone (widths θ) :=
  monotone_nat_of_le_succ (fun i => h.increase (h.width i))

theorem Small.double (h : Small θ) (hn : 1 ≤ θ^1000*n) :
    2^n ≤ nextSize θ (nextSize θ n) := by
  apply Nat.le_floor
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have h2 : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  refine (pow_le_pow_left₀ (by norm_num) h2 n).trans ?_
  rw [← Real.exp_nat_mul,mul_one]
  exact Real.exp_le_exp.mpr (by linarith only [h.next hn,Nat.cast_nonneg (α := ℝ) n])

theorem Small.tower_width (h : Small θ) (i : ℕ) : tower i ≤ widths θ (2*i) := by
  induction i with
  | zero =>
    simp only [tower,mul_zero]
    exact_mod_cast (show (1:ℝ) ≤ widths θ 0 by linarith only [(h.thick (h.width 0)).2])
  | succ i ih =>
    rw [tower,show 2*(i+1) = 2*i+1+1 by omega,widths,widths]
    exact (Nat.pow_le_pow_right (by decide) ih).trans (h.double (h.width _))

#print axioms Small.next
#print axioms Small.width
#print axioms Small.double
#print axioms Small.tower_width
end
end RegularityTowerHeight
