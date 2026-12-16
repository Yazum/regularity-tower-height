import Papers.RegularityTowerHeight.ModelDensity
import Papers.RegularityTowerHeight.RegularPair
import Papers.RegularityTowerHeight.RoundClasses

/- v2 §5.1. Exact test transport for observed tables, with explicit cut error for both means. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype I] [Fintype J] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : X → I} {σ : Y → J} {W V : X × Y → ℝ} {D : I × J → ℝ}
    {A S : Set X} {B T : Set Y} {ξ : ℝ}
variable {a : I → ℝ} {b : J → ℝ} {m : ℕ} {u v ε δ : ℝ}

theorem model_regular (hm : 0 < m) (hπ : Visible π) (hσ : Visible σ) (hd : Bounded D)
    (ha : Models μ π m A a) (hb : Models ν σ m B b) (hu : 0 < u) (hv : 0 < v)
    (hr : regularPair D u v ε a b) (β : ℝ) :
    OK μ ν (pull D π σ) ⟨u,v,β,ε⟩ A B := by
  intro S hS hS' T hT hT' hs ht
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hp : 0 < μ.real S := lt_of_lt_of_le (by rw [ha.2.1]; positivity : 0 < u * μ.real A) hs
  have hq : 0 < ν.real T := lt_of_lt_of_le (by rw [hb.2.1]; positivity : 0 < v * ν.real B) ht
  have hx := model_test hm hπ ha hS hS' (u := u) hs
  have hy := model_test hm hσ hb hT hT' (u := v) ht
  have ht' := mul_pos (hu.trans_le hx.2) (hv.trans_le hy.2)
  rw [model_density hm hπ hσ hS' hT' hd hp hq, model_center hm hπ hσ hd ha hb,
    div_sub' ht'.ne',abs_div,abs_of_pos ht',(div_le_iff₀ ht')]
  rw [mul_comm _ (RegularityTowerHeight.volume (tensor a b) D)]
  exact hr _ _ hx hy

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem close_density (hm : 0 < m) (hδ : 0 < δ)
    (h : Close μ ν W V (cutSize m δ)) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hs : δ / m ≤ μ.real S) (ht : δ / m ≤ ν.real T) :
    |Shores.density μ ν W S T - Shores.density μ ν V S T| ≤ δ / 100 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hp : 0 < δ / m := by positivity
  have hq := mul_pos (hp.trans_le hs) (hp.trans_le ht)
  unfold Shores.density
  rw [← sub_div,abs_div,abs_of_pos hq,div_le_iff₀ hq]
  refine (h S T hS hT).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul hs ht hp.le (hp.trans_le hs).le)
    (by positivity : 0 ≤ δ/100))
  unfold cutSize
  exact le_of_eq (by field_simp)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem close_regular (hm : 0 < m) (hδ : 0 < δ) (hl : δ ≤ 1)
    (h : Close μ ν W V (cutSize m δ)) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (has : 1 / (m:ℝ) ≤ μ.real A) (hbs : 1 / (m:ℝ) ≤ ν.real B)
    {p : Params} (hu : δ ≤ p.u) (hv : δ ≤ p.v)
    (hr : OK μ ν V p A B) {q : Params}
    (hu' : p.u ≤ q.u) (hv' : p.v ≤ q.v) (he : p.ε + δ/50 ≤ q.ε) : OK μ ν W q A B := by
  intro S hs hS T ht hT hs' ht'
  have hx := (mul_le_mul_of_nonneg_right hu' (measureReal_nonneg (μ := μ) (s := A))).trans hs'
  have hy := (mul_le_mul_of_nonneg_right hv' (measureReal_nonneg (μ := ν) (s := B))).trans ht'
  have h₁ := close_density hm hδ h hS hT
    (show δ / m ≤ μ.real S from calc
      _ = δ * (1/m) := by ring
      _ ≤ _ := (mul_le_mul hu has (by positivity) (hδ.trans_le hu).le).trans hx)
    (show δ / m ≤ ν.real T from calc
      _ = δ * (1/m) := by ring
      _ ≤ _ := (mul_le_mul hv hbs (by positivity) (hδ.trans_le hv).le).trans hy)
  have h₂ := close_density hm hδ h ha hb
    ((div_le_div_of_nonneg_right hl (by positivity)).trans has)
    ((div_le_div_of_nonneg_right hl (by positivity)).trans hbs)
  rw [abs_sub_comm] at h₂
  refine (abs_sub_le _ (Shores.density μ ν V S T) _).trans ?_
  refine (add_le_add h₁ ((abs_sub_le _ (Shores.density μ ν V A B) _).trans
    (add_le_add (hr S hs hS T ht hT hx hy) h₂))).trans ?_
  linarith only [he]
end Measured
end V2

#print axioms V2.Measured.model_regular
#print axioms V2.Measured.close_density
#print axioms V2.Measured.close_regular
end
end RegularityTowerHeight
