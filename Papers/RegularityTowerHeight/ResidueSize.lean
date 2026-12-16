import Papers.RegularityTowerHeight.SiteBudget

/- v2 §3.5. The even number of regions, including the rounding in both directions. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {a b ε θ : ℝ}

/-- Twice the floor, to keep the orientation of every residue fixed. -/
def regions (b : ℝ) : ℕ := 2 * ⌊1/(2*10^6*b)⌋₊
def depth (a b ε : ℝ) : ℕ := ⌊(1/10^30)*(1/(b*ε^2*a))⌋₊

theorem regions_even (b : ℝ) : 2 ∣ regions b := dvd_mul_right _ _

theorem floor_window {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) :
    1/2 ≤ (⌊1/x⌋₊:ℝ)*x ∧ (⌊1/x⌋₊:ℝ)*x ≤ 1 := by
  have hh := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one (1/x))
  exact ⟨by linarith only [hh,hx'],(le_div_iff₀ hx).mp (Nat.floor_le (by positivity))⟩

theorem regions_bounds (hb : 0 < b) (hb' : b ≤ 1/10^20) :
    1/(2*10^6) ≤ (regions b:ℝ)*b ∧ (regions b:ℝ)*b ≤ 1/10^6 := by
  have h := floor_window (x := 2*10^6*b) (by positivity) (by linarith only [hb'])
  unfold regions
  push_cast
  constructor <;> linarith only [h]

theorem regions_valid (h : Small θ) (hb : θ ≤ b) (hb' : b ≤ 1/10^20) :
    0 < regions b ∧ regions b ≤ siteCount θ ∧ 10^6*b ≤ (regions b:ℝ)⁻¹ := by
  obtain ⟨h₁,h₂⟩ := regions_bounds (h.pos.trans_le hb) hb'
  have ht := h.pos
  have hm : 0 < regions b := Nat.pos_of_ne_zero fun he => by norm_num [he] at h₁
  have hs : θ^100 ≤ b := by
    simpa using (pow_le_pow_of_le_one ht.le h.one (by decide : 1 ≤ 100)).trans (by simpa using hb)
  refine ⟨hm,?_,?_⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_left _ (pow_pos ht 100)
    linarith only [h₂,h.site_lower,mul_le_mul_of_nonneg_right hs
      (Nat.cast_nonneg (α := ℝ) (regions b))]
  rw [← one_div,le_div_iff₀ (by exact_mod_cast hm : (0:ℝ) < regions b)]
  linarith only [h₂]
end V2

#print axioms V2.floor_window
#print axioms V2.regions_bounds
#print axioms V2.regions_valid
end
end RegularityTowerHeight
