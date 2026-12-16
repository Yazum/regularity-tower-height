import Papers.RegularityTowerHeight.VerticalChain
import Papers.RegularityTowerHeight.BlockLength
import Papers.RegularityTowerHeight.BaseBounds

/- v2 §§2.1, 2.4. One refinement and the extraction of the two-coordinate reports. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {h k L : ℕ} {δ ξ : ℝ}

theorem one_cost {m : ℕ} (hm : m ≤ tower h) (hk : k ≤ tower h)
    (ht : ⌊1/ξ^2⌋₊ ≤ tower h) (hh : 5 ≤ tower h) :
    k * 2^(m*⌊1/ξ^2⌋₊) ≤ tower (h+3) := by
  have hK : tower h ≤ (tower h)^2 := by nlinarith
  have hK' : (tower h)^2 ≤ (tower h)^3 := by nlinarith
  refine (Nat.mul_le_mul (hk.trans Nat.lt_two_pow_self.le) (Nat.pow_le_pow_right
    (show 0 < 2 by decide) (Nat.mul_le_mul hm ht))).trans ?_
  rw [← pow_add,show tower (h+3) = 2^(2^(2^tower h)) by rw [tower,tower,tower]]
  exact Nat.pow_le_pow_right (by decide) (le_trans (by nlinarith) (cubic_tower hh))

theorem chain_size {X : Type*} [Fintype X] [DecidableEq X] (C : ℕ → Cells X)
    (hc : (C 0).parts.card ≤ 1)
    (hg : ∀ i, (C (i+1)).parts.card ≤ oneCost ξ (C i).parts.card)
    (ht : ⌊1/ξ^2⌋₊ ≤ tower h) (hh : 5 ≤ tower h) (i : ℕ) :
    (C i).parts.card ≤ tower (h + 3*i) := by
  induction i with
  | zero => simpa using hc.trans (show 1 ≤ tower h by omega)
  | succ i ih =>
    have hle := tower_mono (Nat.le_add_right h (3*i))
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (hg i).trans (one_cost ih ih (ht.trans hle) (hh.trans hle))

theorem report_count (hk : k ≤ tower h) (hL : L ≤ tower h) (hh : 5 ≤ tower h) :
    scales L * L * k ≤ tower (h+2) := by
  have hs : scales L ≤ tower h := by
    by_cases h0 : L = 0
    · simp only [h0,scales,Nat.log_zero_right]; omega
    exact Nat.le_trans (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_log_le_self 2 h0)) hL
  refine (Nat.mul_le_mul (Nat.mul_le_mul hs hL) hk).trans ?_
  exact (show tower h*tower h*tower h ≤ 5*(tower h)^3 by nlinarith).trans (cubic_tower hh)

theorem stage_count (hδ : 0 < δ) (ht : 1000 ≤ δ^3 * tower h) (hh : 5 ≤ tower h) :
    ⌊1/(δ^6)^2⌋₊ ≤ tower (h+4) := by
  have ha : 1/δ^3 ≤ (tower h:ℝ) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hb : (tower h:ℝ)^2 ≤ tower (h+2) := by
    have hs : (5:ℝ) ≤ tower h := by exact_mod_cast hh
    nlinarith [tower_cube hh]
  have hc : (δ^6)⁻¹ ≤ (tower (h+2):ℝ) := by
    rw [show (6:ℕ) = 3*2 by decide,pow_mul,← inv_pow,← one_div]
    exact (pow_le_pow_left₀ (by positivity) ha 2).trans hb
  have hd := (refinement_cap (by positivity : 0 < δ^6) (hh.trans (tower_mono (by omega))) hc).2
  refine le_trans ?_ hd
  exact (Nat.floor_mono (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2)
    (by positivity))).trans (Nat.le_succ _)
end V2

#print axioms V2.one_cost
#print axioms V2.chain_size
#print axioms V2.report_count
#print axioms V2.stage_count
end
end RegularityTowerHeight
