import Papers.RegularityTowerHeight.SignedSignal
import Papers.RegularityTowerHeight.ActiveSites

/- §3.3. A sufficiently clean active column or its reflection witnesses a deviation. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace SitePrediction
variable {X Y J : Type*} [Fintype X] {μ : X → ℝ}
    {W : X × Y → ℝ} {R : J → Bool → X → Prop} {ε : ℝ}
    {y y' : Y} {k : J}

theorem reversal_detect (hm : Law μ) (he : 0 ≤ ε) (hr : ∀ b, 0 < event μ (R k b))
    (Z : X → Y → ℝ) (hn : noiseMass μ (R k true) Z y ≤ 1/2)
    {g : ℝ} (hg : 8*ε < |g|) (hg' : |g| ≤ 1/4)
    (hw : ∀ x, R k true x → W (x,y) = clip (Z x y + g) ∧ W (x,y') = clip (-Z x y + g))
    (hz : ∀ x, R k false x → W (x,y) + W (x,y') = 1) :
    tail μ W R ε k y ∨ tail μ W R ε k y' := by
  have h0 := zero_signal hm (hr false) hz
  have h1 := one_signal hm (hr true) hg' Z hw
  have hs : g^2 ≤ g*(rowMean μ W (R k true) y + rowMean μ W (R k true) y' - 1) := by
    linarith only [h1,mul_le_mul_of_nonneg_left hn (sq_nonneg g)]
  by_contra hnot
  have h := not_or.mp hnot
  unfold tail at h
  have h2 : |rowMean μ W (R k true) y + rowMean μ W (R k true) y' - 1| ≤ 8*ε := by
    rw [abs_le]
    constructor <;> linarith only [h0,abs_le.mp (le_of_not_gt h.1),abs_le.mp (le_of_not_gt h.2)]
  have ht := (hs.trans (le_abs_self _))
  rw [abs_mul] at ht
  have hh := ht.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg g))
  have hl := mul_lt_mul_of_pos_left hg (by linarith : 0 < |g|)
  rw [← sq, sq_abs] at hl
  exact hl.not_ge hh

end SitePrediction

#print axioms SitePrediction.reversal_detect
end
end RegularityTowerHeight
