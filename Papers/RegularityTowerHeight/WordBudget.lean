import Papers.RegularityTowerHeight.LabelGrowth
import Papers.RegularityTowerHeight.WordTable

/- §3.2. Verify the exact exponential row count for the greedy alternative. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open Real

variable {θ ζ p h : ℝ} {n : ℕ}

theorem Small.word_budget (hs : Small θ) (hn : 1 ≤ θ^1000*n)
    (hz : 128*θ ≤ ζ^2) (hp : θ ≤ p) :
    (nextSize θ n:ℝ)+1 < exp (n*(ζ*p^2/8)^2) := by
  have hθ := hs.pos
  have h1 := pow_le_pow_left₀ hθ.le hp 4
  have h2 := mul_le_mul hz h1 (pow_nonneg hθ.le _) (sq_nonneg _)
  have h3 := pow_le_pow_of_le_one hθ.le hs.one (by decide : 5 ≤ 300)
  have h4 : 2*θ^300 ≤ (ζ*p^2/8)^2 := by linarith only [h2,h3]
  have hh : 2 ≤ exp (θ^300*n) := by
    linarith only [(hs.thick hn).1,Real.add_one_le_exp (θ^300*n)]
  refine lt_of_lt_of_le ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h4
    (Nat.cast_nonneg n)))
  rw [show (n:ℝ) * (2 * θ^300) = θ^300*n + θ^300*n by ring,Real.exp_add]
  have hg : (nextSize θ n:ℝ) ≤ exp (θ^300*n) := Nat.floor_le (Real.exp_pos _).le
  nlinarith only [hg,hh]

def frequency (h : ℝ) (n : ℕ) := (⌈h*n⌉₊:ℝ) / n

theorem Small.freq (hs : Small θ) (hn : 1 ≤ θ^1000*n) (hh : θ ≤ h) :
    h ≤ frequency h n ∧ frequency h n ≤ 2*h ∧ (⌈h*n⌉₊:ℝ) = frequency h n*n := by
  have hx := (hs.thick hn).2
  have hn' : 0 < (n:ℝ) := by linarith
  have ht : θ^1000 ≤ θ := by
    simpa only [pow_one] using (pow_le_pow_of_le_one hs.pos.le hs.one (by decide : 1 ≤ 1000))
  have hy := hn.trans (mul_le_mul_of_nonneg_right (ht.trans hh) hn'.le)
  unfold frequency
  exact ⟨(le_div_iff₀ hn').mpr (Nat.le_ceil _),(div_le_iff₀ hn').mpr
    (by linarith only [hy,Nat.ceil_lt_add_one (show 0 ≤ h*n by linarith)]),
    (div_mul_cancel₀ _ hn'.ne').symm⟩

theorem Small.words (hs : Small θ) (hz : 128*θ ≤ ζ^2) (hz0 : 0 < ζ) (hz' : ζ ≤ 1)
    (hh : θ ≤ h) (hh' : h ≤ 1/4) (i : ℕ) :
    Nonempty (WordTable (Fin (widths θ (i+1))) (widths θ i) (frequency h (widths θ i)) ζ) := by
  obtain ⟨hl,hu,he⟩ := hs.freq (hs.width i) hh
  apply word_table he ((hs.pos.trans_le hh).trans_le hl) (by linarith) hz0 hz'
  rw [Fintype.card_fin,widths]
  exact hs.word_budget (hs.width i) hz (hh.trans hl)

#print axioms Small.word_budget
#print axioms Small.freq
#print axioms Small.words
end
end RegularityTowerHeight
