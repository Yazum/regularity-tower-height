import Papers.RegularityTowerHeight.CyclicInterval
import Papers.RegularityTowerHeight.WindowLength

/- v2 §2.4. Use exactly the prescribed ceiling and actual number of cyclic scales. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {δ : ℝ} {L : ℕ}

def blockLength (δ : ℝ) := ⌈1/(Real.sqrt δ * Real.log (1/δ))⌉₊

theorem block_length (hδ : 0 < δ) (hl : 72 ≤ Real.log (1/δ)) :
    0 < blockLength δ ∧
    1 ≤ 64 * δ * ((blockLength δ:ℝ)*scales (blockLength δ))^2 ∧
    (blockLength δ:ℝ)*Real.sqrt δ * Real.log (1/δ) ≤ 2 := by
  let r := ⌊Real.log (1/δ) / 6⌋₊ - 2
  have he : (r+2:ℕ) = ⌊Real.log (1/δ) / 6⌋₊ :=
    Nat.sub_add_cancel (Nat.le_floor (by push_cast;linarith))
  have h1 : 6*((r+2:ℕ):ℝ) ≤ Real.log (1/δ) := by
    rw [he]
    linarith only [Nat.floor_le (by linarith : 0 ≤ Real.log (1/δ) / 6)]
  have h2 : Real.log (1/δ) ≤ 8*(r:ℝ) := by
    have H := Nat.lt_floor_add_one (Real.log (1/δ) / 6)
    rw [← he] at H
    push_cast at H
    linarith
  have h3 := level_capacity hδ h1
  rw [pow_add] at h3
  push_cast at h3
  have hp : 0 < Real.log (1/δ) := by linarith
  let y := Real.sqrt δ * Real.log (1/δ)
  have hy : 0 < y := by unfold y; positivity
  have ha : (2:ℝ)^r ≤ 1/y := by
    rw [le_div_iff₀ hy]
    unfold y
    linarith only [h3,mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ (2:ℝ)^r * Real.sqrt δ),
      show 0 ≤ (2:ℝ)^r * Real.sqrt δ by positivity]
  let L := blockLength δ
  have hc : 1/y ≤ (L:ℝ) := Nat.le_ceil _
  have hu : 1 ≤ (2:ℝ)^r := one_le_pow₀ (by norm_num)
  have hL : 2^r ≤ L := by exact_mod_cast ha.trans hc
  have hs : Real.log (1/δ) ≤ 8*(scales L:ℝ) :=
    h2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      ((Nat.le_log_of_pow_le (by decide) hL).trans (Nat.le_succ _))) (by norm_num))
  refine ⟨lt_of_lt_of_le (by positivity) hL,?_,?_⟩
  · have h4 : 1 ≤ (L:ℝ)*Real.sqrt δ*(8*(scales L:ℝ)) := by
      rw [mul_assoc]
      exact ((div_le_iff₀ hy).mp hc).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity))
    have h5 := one_le_pow₀ h4 (n := 2)
    rw [mul_pow,mul_pow,Real.sq_sqrt hδ.le] at h5
    change 1 ≤ 64*δ*((L:ℝ)*scales L)^2
    linarith only [h5]
  · have h4 : (L:ℝ) < 1/y + 1 := Nat.ceil_lt_add_one (by positivity)
    have h5 : (L:ℝ) ≤ 2/y := by
      rw [show (2:ℝ) = 1+1 by norm_num,add_div]
      exact h4.le.trans (add_le_add le_rfl (hu.trans ha))
    rw [mul_assoc]
    exact (le_div_iff₀ hy).mp h5
end V2

#print axioms V2.block_length
end
end RegularityTowerHeight
