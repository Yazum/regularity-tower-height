import Papers.RegularityTowerHeight.SiteBudget

/- v2 §5.2. The denominator divisibility is required only at arbitrarily large chosen orders. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
def graphCut (d : ℝ) (M : ℕ) := d^4/(100*(M:ℝ)^2)

theorem draw_order {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) {M k : ℕ}
    (hM : 0 < M) (hk : 0 < k) (N : ℕ) :
    ∃ n ≥ N, k ∣ n ∧ 0 < n ∧ 4*(M:ℝ)/d ≤ n ∧ (M:ℝ)*(2/d+1) ≤ n ∧
      192 < (graphCut d M)^2*n ∧ 2 ≤ graphCut d M*n := by
  let ξ := graphCut d M
  have hξ : 0 < ξ := by unfold ξ graphCut;positivity
  obtain ⟨l,hl⟩ := exists_nat_gt (max (N:ℝ) (max (4*(M:ℝ)/d) (max (192/ξ^2) (2/ξ))))
  let n := k*l
  have hn : (l:ℝ) ≤ n := by exact_mod_cast Nat.le_mul_of_pos_left l hk
  obtain ⟨hN,hh⟩ := max_lt_iff.mp (hl.trans_le hn)
  obtain ⟨hsize,hbig⟩ := max_lt_iff.mp hh
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hbig
  have hN' : N < n := by exact_mod_cast hN
  refine ⟨n,hN'.le,dvd_mul_right _ _,(Nat.zero_le _).trans_lt hN',hsize.le,?_,?_,?_⟩
  · refine le_trans ?_ hsize.le
    rw [le_div_iff₀ hd,mul_assoc,add_mul,div_mul_cancel₀ _ hd.ne',one_mul]
    linarith only [mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α := ℝ) M),
      Nat.cast_nonneg (α := ℝ) M]
  · exact ((div_lt_iff₀ (sq_pos_of_pos hξ)).mp h₁).trans_eq (mul_comm _ _)
  exact ((div_lt_iff₀ hξ).mp h₂).le.trans_eq (mul_comm _ _)
end V2

#print axioms V2.draw_order
end
end RegularityTowerHeight
