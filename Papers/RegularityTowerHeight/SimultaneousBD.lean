import Papers.RegularityTowerHeight.PairMean
import Papers.RegularityTowerHeight.BoundedDifferences

/- v2 (3.2). A single outcome for all tests, including both signs. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Real
variable {Ω I J : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype J]
  {w : I → Ω → ℝ} {c : I → ℝ} {V r p : ℝ}

theorem simultaneous_bd (hw : ∀ i, Law (w i)) (hc : ∀ i, 0 ≤ c i)
    (f : J → (I → Ω) → ℝ) (hf : ∀ j, Influence c (f j))
    (hr : 0 < r) (hv : 0 < V) (hb : ∑ i, (c i)^2 ≤ V)
    (hs : 2 * (Fintype.card J:ℝ) < exp (2*r^2/V)) :
    ∃ z, ∀ j, |f j z - volume (productLaw w) (f j)| < r := by
  let E := fun j z => r ≤ |f j z - volume (productLaw w) (f j)|
  have h := prod_law hw
  by_contra! hn
  have hl (z) : 1 ≤ ∑ j, flag (E j z) := by
    obtain ⟨j,hj⟩ := hn z
    exact (show (1:ℝ) = flag (E j z) from (if_pos hj).symm).trans_le
      (single_le_sum (f := fun i => flag (E i z)) (fun _ _ => (flag_bounds _).1) (mem_univ j))
  have hm := (h.const 1).symm.trans_le (h.mono hl)
  rw [vol_sum] at hm
  have hu := hm.trans (sum_le_sum (fun i _ => bounded_differences hw hc (hf i) hr hv hb))
  rw [sum_const,card_univ,nsmul_eq_mul,neg_mul,neg_div,exp_neg,← mul_assoc,
    ← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at hu
  linarith only [hs,hu]

theorem table_choice [Nonempty I] (hp : 0 ≤ p) (hq : p ≤ 1)
    (f : J → (I → Bool) → ℝ) (hf : ∀ j, Influence (fun _ => 2/(Fintype.card I:ℝ)) (f j))
    (hr : 0 < r)
    (hs : 2 * (Fintype.card J:ℝ) < exp ((Fintype.card I:ℝ)*r^2/2)) :
    ∃ z, ∀ j, |f j z - volume (trials I p) (f j)| < r := by
  have hn : (0:ℝ) < Fintype.card I := by positivity
  refine simultaneous_bd (fun _ => coin_law hp hq) (fun _ => by positivity) f hf hr
    (by positivity : 0 < 4/(Fintype.card I:ℝ)) ?_ ?_
  · rw [sum_const,card_univ,nsmul_eq_mul]
    apply le_of_eq
    field_simp
    ring
  · refine hs.trans_eq (congrArg exp ?_)
    field_simp
    ring
end V2

#print axioms V2.simultaneous_bd
#print axioms V2.table_choice
end
end RegularityTowerHeight
