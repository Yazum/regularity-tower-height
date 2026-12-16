import Papers.RegularityTowerHeight.SiteBudget

/- §3.4. Simultaneous selection with separate row and cut budgets. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open Real
open scoped Classical
variable {s : ℕ} {ξ : ℝ} {I A B Ω : Type*} [Fintype I] [Fintype A] [Fintype B] [Fintype Ω]

def thresholdSize (s : ℕ) : A ⊕ B → ℕ := Sum.elim (fun _ => s) (fun _ => s^2)

omit [Fintype I] in
theorem SiteBudget.union (h : SiteBudget s ξ)
    (S : A ⊕ B → Finset I)
    (hS : ∀ j, (S j).card ≤ thresholdSize s j)
    (ha : Fintype.card A ≤ 4*s^2) (hb : Fintype.card B ≤ 2*s*(2^s*2^s)) :
    (∑ j, exp ((S j).card*(ξ/8)^2 - ξ/8*(ξ/4*thresholdSize s j))) < 1 := by
  have hh (j : A ⊕ B) :
      exp ((S j).card*(ξ/8)^2 - ξ/8*(ξ/4*thresholdSize s j)) ≤
        exp (-(thresholdSize s j:ℝ)*(ξ/8)^2) := by
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (hS j))
      (sq_nonneg (ξ/8))]
  apply lt_of_le_of_lt (sum_le_sum fun j _ => hh j)
  rw [Fintype.sum_sum_type]
  simp only [thresholdSize,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,nsmul_eq_mul,
    Nat.cast_pow]
  have ha' := Nat.cast_le (α := ℝ) |>.mpr ha
  have hb' := Nat.cast_le (α := ℝ) |>.mpr hb
  push_cast at ha' hb'
  have h1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha' (exp_pos _).le) h.two_errors.1
  have h2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb' (exp_pos _).le) h.two_errors.2
  linarith only [h1,h2]

theorem SiteBudget.sample [DecidableEq I] (h : SiteBudget s ξ)
    {w : Ω → ℝ} (hw : Law w) (S : A ⊕ B → Finset I)
    (hS : ∀ j, (S j).card ≤ thresholdSize s j)
    (ha : Fintype.card A ≤ 4*s^2) (hb : Fintype.card B ≤ 2*s*(2^s*2^s))
    (f : A ⊕ B → I → Ω → ℝ) (hf : ∀ j i b, |f j i b| ≤ 1)
    (hc : ∀ j i, volume w (f j i) = 0) :
    ∃ a : I → Ω, ∀ j, ∑ i ∈ S j, f j i (a i) < ξ/4 * thresholdSize s j := by
  let g := fun (j : A ⊕ B) i b => if i ∈ S j then f j i b else 0
  have hg (j i b) : |g j i b| ≤ 1 := by
    unfold g
    split
    · exact hf _ _ _
    · norm_num
  have hz (j i) : volume w (g j i) = 0 := by
    by_cases hm : i ∈ S j
    · rw [show g j i = f j i by funext; simp [g,hm],hc]
    rw [show g j i = fun _ => 0 by funext; simp [g,hm],hw.const]
  obtain ⟨a,hg'⟩ := many_tests hw g S (fun j => ξ/4 * thresholdSize s j) hg hz
    (fun j i hi b => if_neg hi) (by linarith [h.low]) (by linarith [h.high]) (h.union S hS ha hb)
  refine ⟨a,fun j => ?_⟩
  have hu := hg' j
  simp only [g,← sum_filter] at hu
  rwa [show univ.filter (fun i => i ∈ S j) = S j by ext; simp] at hu

#print axioms SiteBudget.union
#print axioms SiteBudget.sample
end
end RegularityTowerHeight
