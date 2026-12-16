import Papers.RegularityTowerHeight.CoupledTest

/- v2 §5.1. Independent endpoint couplings, then the two cuts with factors 4 and 1. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] [DecidableEq X] {H : Cells X}
    {V W : X × X → ℝ} {x y a b u v z w : X → ℝ} {τ ζ m : ℝ}

theorem step_side (hc : constantOn (blocks H H) V) (hv : Bounded V)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i)
    (ha : Dominated H z x) (hb : Dominated H w y)
    (h₁ : ∑ i, x i ≤ 1) (h₂ : ∑ i, y i ≤ 1)
    (h₃ : (∑ i, x i) - ∑ i, z i ≤ τ) (h₄ : (∑ i, y i) - ∑ i, w i ≤ τ) :
    volume (tensor x y) V ≤ volume (tensor z w) V + 2*τ := by
  have hg := (le_abs_self _).trans (step_gap hc
    (fun i => (abs_of_nonneg (hv i).1).trans_le (hv i).2) hx hw ha hb)
  have h := mul_le_of_le_one_right (sub_nonneg.mpr ha.sum_le) h₂
  have k := mul_le_of_le_one_left (sub_nonneg.mpr hb.sum_le) (ha.sum_le.trans h₁)
  linarith only [hg,h,k,h₃,h₄]

theorem coupled_step (hc : constantOn (blocks H H) V) (hv : Bounded V)
    (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i)
    (ha : Dominated H z x) (hb : Dominated H w y)
    (ha' : Dominated H z u) (hb' : Dominated H w v)
    (he : (∑ i, u i) = ∑ i, x i) (hf : (∑ i, v i) = ∑ i, y i)
    (h₁ : ∑ i, x i ≤ 1) (h₂ : ∑ i, y i ≤ 1)
    (h₃ : (∑ i, x i) - ∑ i, z i ≤ τ) (h₄ : (∑ i, y i) - ∑ i, w i ≤ τ) :
    |volume (tensor x y) V - volume (tensor u v) V| ≤ 2*τ := by
  have ha₁ := step_between hc hv hx hw ha hb
  have ha₂ := step_between hc hv hu hw ha' hb'
  have hb₁ := step_side hc hv hx hw ha hb h₁ h₂ h₃ h₄
  have hb₂ := step_side hc hv hu hw ha' hb' (τ := τ) (he.trans_le h₁) (hf.trans_le h₂)
    (by rw [he];exact h₃) (by rw [hf];exact h₄)
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

omit [DecidableEq X] in
theorem two_cuts (h : Weak W V ζ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2*m * uniform X i)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 2*m * uniform X i)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ m * uniform X i)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ m * uniform X i)
    (hc : |volume (tensor x y) V - volume (tensor u v) V| ≤ 2*τ) :
    |volume (tensor x y) W - volume (tensor u v) W| ≤ 2*τ + 5*m^2 * ζ := by
  have h1 := h.scaled 0 hx hy
  have h2 := h.scaled 0 hu hv
  simp only [sub_zero] at h1 h2
  refine (abs_sub_le _ (volume (tensor x y) V) _).trans ?_
  have h3 := abs_sub_le (volume (tensor x y) V) (volume (tensor u v) V) (volume (tensor u v) W)
  rw [abs_sub_comm (volume (tensor u v) W)] at h2
  linarith only [h1,h2,h3,hc]
end V2

#print axioms V2.step_side
#print axioms V2.coupled_step
#print axioms V2.two_cuts
end
end RegularityTowerHeight
