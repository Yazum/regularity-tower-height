import Papers.RegularityTowerHeight.ClassicalOptimal
import Papers.RegularityTowerHeight.HiddenColumn
import Papers.RegularityTowerHeight.CommonRound

/- v2 Theorem 1.1, both bounds by the revised route. Halve the parameter before rounding. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {ε : ℝ}

def commonRadius := min (1/64 : ℝ) (1/Real.exp 72)

theorem common_bound (he : 0 < ε) (hsmall : ε ≤ commonRadius) :
    (lgStar (R ε he):ℝ) ≤ 32 * upperConstant * scale ε := by
  have he' := hsmall.trans (min_le_left _ _)
  have he'' := hsmall.trans (min_le_right _ _)
  have hlog : 72 ≤ Real.log (1/ε) := by
    rw [← Real.exp_le_exp,Real.exp_log (by positivity : 0 < 1/ε)]
    rw [le_div_iff₀ he,mul_comm]
    exact (le_div_iff₀ (Real.exp_pos _)).mp he''
  let δ := ε/2
  have hδ : 0 < δ := by unfold δ;positivity
  have hd : δ ≤ ε := by unfold δ;linarith
  have hl := Real.log_le_log (by positivity : 0 < 1/ε) (one_div_le_one_div_of_le hδ hd)
  obtain ⟨j,hj,h5,ht,hh⟩ := common_upper.{0} hδ (hd.trans he') (hlog.trans hl)
  have hv : Valid ε (tower (j+11)) := by
    rw [show ε = 2*δ by unfold δ;ring]
    refine valid_two hδ (by linarith) h5 ht ?_
    intro n hn G inst
    letI : NeZero n := ⟨hn.ne'⟩
    exact hj (adjacency_bounds G) (adjacency_swap G)
  have hr : lgStar (R ε he) ≤ j+11 := (lgStar_le_iff _ _).mpr ((valid_iff he _).mp hv)
  have hs : Real.sqrt ε ≤ 2*Real.sqrt δ := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt hδ.le]
    exact ⟨by positivity,by unfold δ;linarith⟩
  have ha : ε^4 * Real.sqrt ε ≤ 32 * (δ^4 * Real.sqrt δ) := by
    refine (mul_le_mul_of_nonneg_left hs (pow_nonneg he.le 4)).trans_eq ?_
    unfold δ
    ring
  have hp : 0 < Real.log (1/ε) := by linarith
  rw [scale_identity he,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have hh' := mul_le_mul ha hl hp.le (by positivity)
  have hh'' := mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr hr) hh' (by positivity) (by positivity)
  linarith only [hh'',hh]

theorem classical_upper_v2 :
    ∃ C e : ℝ, 0 < C ∧ 0 < e ∧ e < 1/2 ∧
      ∀ ε : ℝ, ∀ he : 0 < ε, ε ≤ e → (lgStar (R ε he) : ℝ) ≤ C * scale ε :=
  ⟨32*upperConstant,commonRadius,by unfold upperConstant;norm_num,by unfold commonRadius;positivity,
    (min_le_left _ _).trans_lt (by norm_num),fun _ he h => common_bound he h⟩

theorem theorem_1_1 : ExactStatement := combine_classical classical_upper_v2

theorem candidate_v2 : Candidate := candidate_iff_exact.mpr theorem_1_1
end V2

#print axioms V2.common_bound
#print axioms V2.classical_upper_v2
#print axioms V2.theorem_1_1
#print axioms V2.candidate_v2
end
end RegularityTowerHeight
