import Papers.RegularityTowerHeight.TinyScale
import Papers.RegularityTowerHeight.ResidueSize
import Papers.RegularityTowerHeight.LastLabel

/- v2 §3.5. The actual binary log-star cutoff with one absolute constant for both kernel and graph. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Shores
variable {p : Params} {t : ℝ}

def obstructionSize (p : Params) (t : ℝ) :=
  cutoff (widths (minimum p t) (depth (t*threshold p) (t*p.b) (t*p.ε)))

theorem rate_large (h : p.small (1/10^24)) : (10:ℝ)^36 ≤ p.rate := by
  obtain ⟨hu,hv,hb,he⟩ := params_bounds p
  have hp := h.1.trans_le (hu.1.trans (le_max_left p.u p.v))
  have hb' := h.1.trans_le hb.1
  have he' := h.1.trans_le he.1
  have he₁ : p.ε^2 ≤ 1 := pow_le_one₀ he'.le (by linarith only [he.2,h.2.1])
  rw [Params.rate,le_div_iff₀ (by positivity)]
  have hu' := mul_le_mul (mul_le_mul (hb.2.trans h.2.1) he₁ (sq_nonneg _) (by norm_num))
    ((max_le hu.2 hv.2).trans h.2.1) hp.le (by norm_num)
  linarith only [hu']

theorem scaled_depth (h : p.small (1/10^24)) (ht : 1 ≤ t) (ht' : t ≤ 10) :
    p.rate/10^34 < (depth (t*threshold p) (t*p.b) (t*p.ε):ℝ)+1 := by
  obtain ⟨hu,_,hb,he⟩ := params_bounds p
  have hp := h.1.trans_le (hu.1.trans (le_max_left p.u p.v))
  have hb' := h.1.trans_le hb.1
  have he' := h.1.trans_le he.1
  have ht₀ : 0 < t := by linarith
  unfold depth
  refine lt_of_le_of_lt ?_ (Nat.lt_floor_add_one _)
  rw [Params.rate,threshold,mul_one_div]
  field_simp
  linarith only [pow_le_pow_left₀ ht₀.le ht' 4]

theorem cutoff_rate (h : p.small (1/10^24)) (ht : 1 ≤ t) (ht' : t ≤ 10)
    {k : ℕ} (hk : obstructionSize p t < k) :
    1/10^35 * p.rate ≤ (lgStar k:ℝ) := by
  have hs := (tiny_scale h ht ht').small
  have hx := height_from_cutoff hs hk
  linarith only [hx,rate_large h,scaled_depth h ht ht']

theorem obstruction_pos (h : p.small (1/10^24)) (ht : 1 ≤ t) (ht' : t ≤ 10) :
    0 < obstructionSize p t := by
  have hd : 2*0+1 ≤ depth (t*threshold p) (t*p.b) (t*p.ε) := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [scaled_depth h ht ht',rate_large h]
  exact (tower_lower 0).trans_le ((tiny_scale h ht ht').small.cutoff_height hd)
end V2

#print axioms V2.rate_large
#print axioms V2.scaled_depth
#print axioms V2.cutoff_rate
#print axioms V2.obstruction_pos
end
end RegularityTowerHeight
