import Papers.RegularityTowerHeight.SimultaneousBD

/- v2 §5.2. Independent Bernoulli draws with the specified entry probabilities. One choice for the entire cut family. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Real
variable {n : ℕ} {ξ : ℝ}
abbrev CutPair (n : ℕ) := Finset (Fin n) × Finset (Fin n)

def edgeLaw (D : Table n) (e : Cell n) := coin (D e.1 e.2)

def cutSum (D : Table n) (C : Cell n → ℝ) (z : Cell n → Bool) :=
  ∑ e, C e * (D e.1 e.2 - bit (z e))

theorem cut_center (D : Table n) (hd : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (C : Cell n → ℝ) :
    volume (productLaw (edgeLaw D)) (cutSum D C) = 0 := by
  have h (e : Cell n) : Law (edgeLaw D e) := coin_law (hd _ _).1 (hd _ _).2
  have he (e : Cell n) :
      volume (productLaw (edgeLaw D)) (fun z => bit (z e)) = D e.1 e.2 := by
    rw [← average_total h e]
    have hi (x : Cell n → Bool) :
        averageAt (edgeLaw D) e (fun z => bit (z e)) x = D e.1 e.2 := by
      simp [averageAt,volume,edgeLaw,coin,bit]
    rw [funext hi,(prod_law h).const]
  unfold cutSum
  rw [vol_sum]
  simp only [vol_smul,vol_sub,(prod_law h).const,he,sub_self,mul_zero,sum_const_zero]

theorem cut_change (D : Table n) (C : Cell n → ℝ) (hc : ∀ e, |C e| ≤ 2) :
    Influence (fun _ => 2) (cutSum D C) := by
  intro i x y h
  rw [cutSum,cutSum,← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _) (by
    intro j _ hj
    rw [h j hj,sub_self])]
  refine (le_abs_self _).trans ?_
  rw [← mul_sub,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hc i)
  rw [sub_sub_sub_cancel_left]
  cases x i <;> cases y i <;> norm_num [bit]

theorem cut_budget (hn : 1 ≤ (n:ℝ)) (hξ : 192 < ξ^2*n) :
    2*(Fintype.card (CutPair n):ℝ) < exp (2*(ξ*(n:ℝ)^2/2)^2 / (4*(n:ℝ)^2)) := by
  have hcard : 2*(Fintype.card (CutPair n):ℝ) ≤ exp (3*n) := by
    have h₂ : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
    have hh : (2:ℝ)^n ≤ exp (n:ℝ) := by
      simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) h₂ n
    rw [show 3*(n:ℝ) = n+(n+n:ℝ) by ring,exp_add,exp_add]
    simp only [CutPair,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul (h₂.trans (exp_le_exp.mpr hn))
      (mul_le_mul hh hh (by positivity) (exp_pos _).le) (by positivity) (exp_pos _).le
  refine hcard.trans_lt (exp_lt_exp.mpr ?_)
  have hn' : 0 < (n:ℝ) := by linarith
  rw [lt_div_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_right hξ (pow_pos hn' 3),pow_pos hn' 3]

theorem draw_edges (D : Table n) (hd : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    (C : CutPair n → Cell n → ℝ) (hc : ∀ u e, |C u e| ≤ 2)
    (hx : 0 < ξ) (hn : 1 ≤ (n:ℝ)) (hξ : 192 < ξ^2*n) :
    ∃ z, ∀ u, |cutSum D (C u) z| < ξ*(n:ℝ)^2/2 := by
  have hn' : 0 < (n:ℝ) := by linarith
  have hw (e : Cell n) : Law (edgeLaw D e) := coin_law (hd _ _).1 (hd _ _).2
  obtain ⟨z,hz⟩ := simultaneous_bd hw (fun _ => by norm_num : ∀ _ : Cell n, (0:ℝ) ≤ 2)
    (fun u => cutSum D (C u)) (fun u => cut_change D _ (hc u)) (by positivity : 0 < ξ*(n:ℝ)^2/2)
    (by positivity : 0 < 4*(n:ℝ)^2) (by simp [Cell]; exact le_of_eq (by ring)) (cut_budget hn hξ)
  exact ⟨z,fun u => by simpa only [cut_center D hd,sub_zero] using hz u⟩
end V2

#print axioms V2.cut_center
#print axioms V2.cut_change
#print axioms V2.cut_budget
#print axioms V2.draw_edges
end
end RegularityTowerHeight
