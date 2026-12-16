import Papers.RegularityTowerHeight.BlockCauchy

/- v2 §4.2. Sum (4.1) over a single block before the reset. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {L r : ℕ} {θ : ℝ}

def ordDensity (L r : ℕ) := (1:ℝ)/(16*((L:ℝ)*r))

theorem block_increase (e : ℕ → ℝ) (g c : Fin L × Fin r → ℝ)
    (hL : 0 < L) (hr : 0 < r) (ht : Small θ)
    (hsmall : ((L:ℝ)*r) * Real.sqrt θ ≤ 1/10^20)
    (he : ∀ i : Fin L, 3/2*(e (i.val+1) - e i.val) ≤
      charge * (∑ j, g (i,j)) + 3/2*(charge^2*(10^4*θ)))
    (hs : ∀ z, ordDensity L r * (g z)^2 / 100 ≤ c z + 2*θ^20)
    (hc : ∑ z, c z ≤ 9/4*θ) :
    3/2*(e L-e 0) < 8/100 := by
  have hx := ht.pos
  have hm : (Fintype.card (Fin L × Fin r):ℝ) = (L:ℝ)*r := by simp
  have hg := cauchy_budget g hm (by positivity) ht.pos ht.one hsmall
    (square_budget g c hs hc hm)
  have hsum := sum_le_sum (s := univ) (fun i _ => he i)
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => e (i+1) - e i),
    sum_range_sub, sum_add_distrib,← mul_sum,← Fintype.sum_prod_type,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hy : θ ≤ Real.sqrt θ := by
    nlinarith [Real.sq_sqrt ht.pos.le,Real.sqrt_nonneg θ,ht.one]
  have hz : (L:ℝ)*θ ≤ (L:ℝ)*r*Real.sqrt θ :=
    mul_le_mul (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ r from hr)))
      hy hx.le (by positivity)
  unfold charge at hsum
  linarith only [hz,hsum,hsmall,hg]
end V2

#print axioms V2.block_increase
end
end RegularityTowerHeight
