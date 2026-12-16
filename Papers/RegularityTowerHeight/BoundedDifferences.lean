import Papers.RegularityTowerHeight.ProductMGF

/- v2 §3.2, (3.2). Optimize the exponential bound for both tails. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Real
variable {Ω I J : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype J]
  {w : I → Ω → ℝ} {c : I → ℝ} {V r : ℝ}

theorem one_tail (hw : ∀ i, Law (w i)) (hc : ∀ i, 0 ≤ c i)
    {f : (I → Ω) → ℝ} (hf : Influence c f) (hr : 0 < r) (hv : 0 < V)
    (hb : ∑ i, (c i)^2 ≤ V) :
    event (productLaw w) (fun x => r ≤ f x - volume (productLaw w) f) ≤
      exp (-2*r^2/V) := by
  let t := 4*r/V
  have ht : 0 ≤ t := by unfold t;positivity
  have h := product_mgf hw hc t univ f hf (fun x y hxy =>
    congrArg f (funext fun j => hxy j (mem_univ _)))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (t*r))
  rw [event,← vol_smul,← exp_add]
  refine ((prod_law hw).mono ?_).trans (h.trans (exp_le_exp.mpr ?_))
  · intro x
    simp only [flag]
    split
    next hi =>
      rw [mul_one]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi ht)
    rw [mul_zero]
    exact (exp_pos _).le
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb
    (sq_nonneg t)) (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
  unfold t
  field_simp
  ring

theorem bounded_differences (hw : ∀ i, Law (w i)) (hc : ∀ i, 0 ≤ c i)
    {f : (I → Ω) → ℝ} (hf : Influence c f) (hr : 0 < r) (hv : 0 < V)
    (hb : ∑ i, (c i)^2 ≤ V) :
    event (productLaw w) (fun x => r ≤ |f x - volume (productLaw w) f|) ≤
      2*exp (-2*r^2/V) := by
  have hn : Influence c (fun x => -f x) := by
    intro i x y h
    rw [neg_sub_neg]
    exact hf i y x fun j hj => (h j hj).symm
  rw [two_mul]
  refine ((prod_law hw).event_union ?_).trans
    (add_le_add (one_tail hw hc hf hr hv hb) (one_tail hw hc hn hr hv hb))
  intro x h
  rw [le_abs] at h
  have he : volume (productLaw w) (fun x => -f x) = -volume (productLaw w) f := by
    simp [volume,mul_neg]
  rw [he,neg_sub_neg]
  rcases h with h|h
  · exact Or.inl h
  exact Or.inr (by linarith only [h])
end V2

#print axioms V2.one_tail
#print axioms V2.bounded_differences
end
end RegularityTowerHeight
