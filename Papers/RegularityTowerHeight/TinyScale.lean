import Papers.RegularityTowerHeight.ShoreParameters
import Papers.RegularityTowerHeight.TinyWords

/- v2 §§3.5 and 5. The original joint four-parameter regime, with any common enlargement up to ten. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Shores Real
def threshold (p : Params) := max p.u p.v
def minimum (p : Params) (t : ℝ) := min (t*threshold p) (min (t*p.b) (t*p.ε))

variable {p : Params} {t : ℝ}

theorem tiny_scale (h : p.small (1/10^24)) (ht : 1 ≤ t) (ht' : t ≤ 10) :
    Tiny (minimum p t) (t*threshold p) (t*p.b) (t*p.ε) := by
  obtain ⟨hu,hv,hb,he⟩ := params_bounds p
  have ha : p.lo ≤ threshold p ∧ threshold p ≤ p.hi :=
    ⟨hu.1.trans (le_max_left _ _),max_le hu.2 hv.2⟩
  have hh := h.1.trans_le (hu.1.trans hu.2)
  have hl : p.lo ≤ minimum p t :=
    le_min (ha.1.trans (le_mul_of_one_le_left (h.1.trans_le ha.1).le ht))
      (le_min (hb.1.trans (le_mul_of_one_le_left (h.1.trans_le hb.1).le ht))
        (he.1.trans (le_mul_of_one_le_left (h.1.trans_le he.1).le ht)))
  have hm : minimum p t ≤ t*threshold p := min_le_left _ _
  have hm' : minimum p t ≤ t*p.b := (min_le_right _ _).trans (min_le_left _ _)
  have he' : minimum p t ≤ t*p.ε := (min_le_right _ _).trans (min_le_right _ _)
  have ht₀ : 0 ≤ t := by linarith
  have htop {x : ℝ} (hx : x ≤ p.hi) : t*x ≤ 10*p.hi :=
    (mul_le_mul_of_nonneg_left hx ht₀).trans (mul_le_mul_of_nonneg_right ht' hh.le)
  have hu' := htop ha.2
  have hv' := htop hb.2
  have hw' := htop he.2
  have hθ := h.1.trans_le hl
  have hupper : minimum p t ≤ 1/8 := by linarith only [hm,hu',h.2.1]
  have hlog : 0 ≤ Real.log (1/minimum p t) :=
    log_nonneg ((one_le_div hθ).mpr (by linarith only [hupper]))
  have hlog' := log_le_log (by positivity : 0 < 1/minimum p t)
    (one_div_le_one_div_of_le h.1 hl)
  refine ⟨⟨⟨hθ,hupper⟩,hm,hm',?_,hθ.trans_le he',?_⟩,he',?_,?_,?_,?_⟩
  · linarith only [hu',h.2.1]
  · linarith only [hw',h.2.1]
  · linarith only [hu',h.2.1]
  · linarith only [hv',h.2.1]
  · linarith only [hw',h.2.1]
  have hprod := mul_le_mul hu' (pow_le_pow_left₀ hlog hlog' 2)
    (sq_nonneg _) (by positivity)
  linarith only [hprod,h.2.2]
end V2

#print axioms V2.tiny_scale
end
end RegularityTowerHeight
