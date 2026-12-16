import Papers.RegularityTowerHeight.SiteBudget

/- v2 Lemma 3.2. Explicit numerical implication from the two detection bounds and the quadratic charge. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Real
variable {θ w G M B D C : ℝ}

theorem post_error (h : Small θ) :
    1 / sqrt (siteCount θ) ≤ θ^50 := by
  have hp : (0:ℝ) < siteCount θ := by exact_mod_cast h.site_budget.pos
  apply (div_le_iff₀ (sqrt_pos.mpr hp)).mpr
  have ht := h.pos
  refine le_of_sq_le_sq ?_ (mul_nonneg (pow_nonneg ht.le _) (sqrt_nonneg _))
  rw [mul_pow,sq_sqrt hp.le,← pow_mul]
  norm_num
  exact h.site_lower

theorem charge_bound (h : Small θ) (hw : θ^2 ≤ w) (hg : 0 ≤ G)
    (hb : 0 ≤ B) (hb' : B ≤ 9/4)
    (hc : C^2 ≤ B*(10*w^2*G + θ^80)) :
    C ≤ w*G/5 + (25/2)*w*B + 2*θ^30 := by
  have ht := h.pos
  have hwp := (pow_pos ht 2).trans_le hw
  have hm : B*θ^80 ≤ 4*θ^60 := by
    have h1 := pow_le_pow_of_le_one ht.le h.one (by decide : 60 ≤ 80)
    linarith only [h1,mul_le_mul_of_nonneg_right hb' (pow_nonneg ht.le 80),pow_pos ht 60]
  have he : 10*w^2*G*B ≤ (w*G/5+(25/2)*w*B)^2 := by
    linarith only [sq_nonneg (w*G/5-(25/2)*w*B)]
  have hz : 0 ≤ w*G/5 + (25/2)*w*B := by positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  linarith only [hc,he,hm,mul_nonneg hz (pow_nonneg ht.le 30)]

theorem detector_bound (h : Small θ) (hw : θ^2 ≤ w) (hg : 0 ≤ G)
    (hb : 0 ≤ B) (hb' : B ≤ 9/4)
    (hm : |M - w*G| ≤ θ^80)
    (hc : C^2 ≤ B*(10*w^2*G + θ^80))
    (hu : D ≤ C + (w*G + θ^80)/2000)
    (hl : M/2 - 16*(M/10^6 + θ^30) - 3/100*w*G - θ^80 - 1/sqrt (siteCount θ) ≤ D) :
    G/100 - θ^20 ≤ B := by
  have ht := h.pos
  have hwp := (pow_pos ht 2).trans_le hw
  have hz : 100 * θ^30 ≤ w * θ^20 := by
    have hl' : 100 * θ^8 ≤ 1 := by linarith only [pow_le_pow_left₀ ht.le h.le 8]
    linarith only [mul_le_mul_of_nonneg_right hl' (pow_nonneg ht.le 22),
      mul_le_mul_of_nonneg_right hw (pow_nonneg ht.le 20)]
  have hh := charge_bound h hw hg hb hb' hc
  have h1 := pow_le_pow_of_le_one ht.le h.one (by decide : 30 ≤ 50)
  have h2 := pow_le_pow_of_le_one ht.le h.one (by decide : 30 ≤ 80)
  apply le_of_mul_le_mul_left _ hwp
  linarith only [hu,hl,abs_le.mp hm,hz,hh,h1,h2,post_error h,
    mul_nonneg hwp.le hg,mul_nonneg hwp.le hb,pow_pos ht 30]
end V2

#print axioms V2.post_error
#print axioms V2.charge_bound
#print axioms V2.detector_bound
end
end RegularityTowerHeight
