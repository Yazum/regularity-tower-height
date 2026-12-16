import Papers.RegularityTowerHeight.ResetAdvance
import Papers.RegularityTowerHeight.InitialWords

/- v2 §3.1. The joint logarithmic condition pays for the actual marker word length. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Real
variable {θ a b ε : ℝ}

structure Tiny (θ a b ε : ℝ) : Prop extends ResetParams θ a b ε where
  le : θ ≤ ε
  size' : a ≤ 1/10^20
  bad' : b ≤ 1/10^20
  error' : ε ≤ 1/10^20
  logarithm : a * Real.log (1/θ)^2 ≤ 1/10^20

theorem word_log (h : Small θ) :
    log ((Fintype.card (Fin (siteCount θ) × Alphabet θ 0):ℝ) + 1) ≤
      4 + 1100 * log (1/θ) := by
  have ht := h.pos
  have hx : 1 ≤ 1/θ := (one_le_div ht).mpr h.one
  have hm (k : ℕ) : (⌈1/θ^k⌉₊:ℝ) ≤ 2*(1/θ)^k := by
    have h' := Nat.ceil_lt_add_one (show 0 ≤ 1/θ^k by positivity)
    rw [div_pow,one_pow]
    have hu := one_le_pow₀ (n := k) hx
    rw [div_pow,one_pow] at hu
    linarith
  have hc : (Fintype.card (Fin (siteCount θ) × Alphabet θ 0):ℝ) + 1 ≤
      5*(1/θ)^1100 := by
    rw [Fintype.card_prod,Nat.cast_mul,Fintype.card_fin]
    change (⌈1/θ^100⌉₊:ℝ) * Fintype.card (Fin ⌈1/θ^1000⌉₊) + 1 ≤ _
    rw [Fintype.card_fin]
    have hh := mul_le_mul (hm 100) (hm 1000) (by positivity) (by positivity)
    rw [mul_mul_mul_comm,← pow_add] at hh
    linarith only [hh,one_le_pow₀ (n := 1100) hx]
  refine (Real.log_le_log (by positivity) hc).trans ?_
  rw [log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]

theorem Tiny.words (h : Tiny θ a b ε) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ 6*(ℓ:ℝ)*a ≤ 1 ∧
      Nonempty (WordTable (Fin (siteCount θ) × Alphabet θ 0) ℓ (1/2) (1/2)) := by
  obtain ⟨ℓ,hℓ,hb,T,_⟩ := initial_words (Fin (siteCount θ) × Alphabet θ 0)
  refine ⟨ℓ,hℓ,?_,⟨T⟩⟩
  have ha := (h.small.pos.trans_le h.size).le
  have h₁ : (ℓ:ℝ) ≤ 8194 * (5 + 1100*log (1/θ)) := by
    linarith only [hb,word_log h.small]
  linarith only [mul_le_mul_of_nonneg_right h₁ ha,h.size',h.logarithm,
    mul_nonneg ha (sq_nonneg (log (1/θ)-1))]
end V2

#print axioms V2.word_log
#print axioms V2.Tiny.words
end
end RegularityTowerHeight
