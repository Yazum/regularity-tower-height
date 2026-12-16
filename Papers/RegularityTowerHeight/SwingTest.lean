import Papers.RegularityTowerHeight.Clipping
import Papers.RegularityTowerHeight.RestrictEvent

/- v2 §3.4. Compare the two sign responses for the row test and the entire slice. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] {u v : X → ℝ} {ε : ℝ}

theorem swing_le (z g : ℝ) (hg : 0 ≤ g) : swing z g ≤ 2*g := by
  unfold swing clip
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem vol_support_le {f g : X → ℝ} (hu : ∀ x, 0 ≤ u x)
    (h : ∀ x, u x ≠ 0 → f x ≤ g x) : volume u f ≤ volume u g := by
  refine sum_le_sum fun x _ => ?_
  by_cases hx : u x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (h x hx) (hu x)

def respond (u v F : X → ℝ) (ε : ℝ) :=
  flag (4*ε < |volume u F - volume v F|)

theorem swing_test (hu : Law u) (hv : Law v) (he : 0 < ε) (hg : 20*ε ≤ 1/4)
    (F G Z T : X → ℝ) (ht : ∀ x, 0 ≤ T x)
    (h₁ : ∀ x, u x ≠ 0 → F x - G x = swing (Z x) (20*ε))
    (h₂ : ∀ x, v x ≠ 0 → F x - G x = swing (Z x) (20*ε*T x)) :
    1/2 - 16*volume u (fun x => Z x ^ 2) - volume v T ≤
      (respond u v F ε + respond u v G ε)/2 := by
  have hpos : 0 ≤ 20*ε := by positivity
  have hrow := vol_support_le (f := fun x => 2*(20*ε)*(1-16*Z x^2))
    (g := fun x => F x - G x) hu.pos (fun x hx => (swing_bound _ _ hpos hg).trans_eq (h₁ x hx).symm)
  rw [vol_smul,vol_sub,hu.const,vol_smul,vol_sub] at hrow
  have hs := vol_support_le (f := fun x => F x - G x)
    (g := fun x => 2*(20*ε)*T x) hv.pos (by
      intro x hx
      change F x - G x ≤ 2*(20*ε)*T x
      rw [h₂ x hx,mul_assoc (2:ℝ)]
      exact swing_le _ _ (mul_nonneg hpos (ht x)))
  rw [vol_sub,vol_smul] at hs
  have hloss : 0 ≤ 16*volume u (fun x => Z x ^ 2) + volume v T :=
    add_nonneg (mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => mul_nonneg (hu.pos _) (sq_nonneg _)))
        (sum_nonneg fun _ _ => mul_nonneg (hv.pos _) (ht _))
  unfold respond
  by_cases h : 16*volume u (fun x => Z x ^ 2) + volume v T ≤ 1/2
  · have hdet := detect (f₁ := volume u F - volume v F)
      (f₂ := volume u G - volume v G) he (by linarith only [hrow,hs]) h
    rcases hdet with h'|h'
    · rw [flag,if_pos h']
      linarith only [hloss,(flag_bounds (4*ε < |volume u G - volume v G|)).1]
    · rw [show flag (4*ε < |volume u G - volume v G|) = 1 by simp [flag,h']]
      linarith only [hloss,(flag_bounds (4*ε < |volume u F - volume v F|)).1]
  linarith only [h,(flag_bounds (4*ε < |volume u G - volume v G|)).1,
    (flag_bounds (4*ε < |volume u F - volume v F|)).1]
end V2

#print axioms V2.swing_le
#print axioms V2.swing_test
end
end RegularityTowerHeight
