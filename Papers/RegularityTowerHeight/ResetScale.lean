import Papers.RegularityTowerHeight.WordBudget

/- §§3.2–3.5. A single choice of t, K and ζ, leaving room for the common construction. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
def amplitude (a : ℝ) := 10^27*a
def loadLimit (a : ℝ) := 10^9*a
def overlap : ℝ := 1/10^17
def useFreq (θ a : ℝ) (j : ℕ) := frequency (amplitude a) (widths θ j)

structure ResetScale (θ a b ε d α : ℝ) : Prop where
  small : Small θ
  tiny : θ ≤ 1/10^40
  base : θ ≤ a
  test : a ≤ 1/10^30
  positive : 0 < ε
  lower : ε ≤ d
  upper : d ≤ 1/40
  density : 0 < α
  cut : 100000000*θ^20 ≤ α
  budget : 45000000*b ≤ α

variable {θ a b ε d α : ℝ}

theorem Small.width_pos (h : Small θ) (i : ℕ) : 0 < widths θ i := by
  exact_mod_cast (show (0:ℝ) < widths θ i by linarith only [(h.thick (h.width i)).2])

theorem ResetScale.positive_a (h : ResetScale θ a b ε d α) : 0 < a :=
  h.small.pos.trans_le h.base

theorem ResetScale.freq (h : ResetScale θ a b ε d α) (i : ℕ) :
    amplitude a ≤ useFreq θ a i ∧ useFreq θ a i ≤ 2*amplitude a := by
  have hh : θ ≤ amplitude a := by unfold amplitude;linarith [h.base,h.positive_a]
  obtain ⟨hl,hr,_⟩ := h.small.freq (h.small.width i) hh
  exact ⟨hl,hr⟩

theorem ResetScale.tables (h : ResetScale θ a b ε d α) (i : ℕ) :
    Nonempty (WordTable (Fin (widths θ (i+1))) (widths θ i) (useFreq θ a i) overlap) := by
  apply h.small.words
  · unfold overlap;linarith only [h.tiny]
  · unfold overlap;norm_num
  · unfold overlap;norm_num
  · unfold amplitude;linarith only [h.base,h.positive_a]
  · unfold amplitude;linarith only [h.test]

theorem ResetScale.valid (h : ResetScale θ a b ε d α) (i : ℕ) :
    0 < useFreq θ a i ∧ useFreq θ a i ≤ 1/2 ∧
    2*a ≤ useFreq θ a i * (1/100000) ∧
    800*(useFreq θ a i * loadLimit a + overlap * useFreq θ a i ^ 2) ≤
      (useFreq θ a i * (1/100000))^2 := by
  obtain ⟨hl,hu⟩ := h.freq i
  unfold amplitude at hl hu
  have hp : 0 < useFreq θ a i := by linarith only [hl,h.positive_a]
  refine ⟨hp,by linarith only [hu,h.test],by linarith only [hl,h.positive_a],?_⟩
  unfold loadLimit overlap
  linarith only [mul_le_mul_of_nonneg_right hl hp.le,sq_nonneg (useFreq θ a i)]

#print axioms Small.width_pos
#print axioms ResetScale.tables
#print axioms ResetScale.valid
end
end RegularityTowerHeight
