import Papers.RegularityTowerHeight.TailTests

/- v2 (3.12). A small or zero test needs no regularity assertion. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y : Type*} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
  {a ε : ℝ} {W : X × Y → ℝ}


theorem sub_event {v : Y → ℝ} (hv : ∀ y, 0 ≤ v y ∧ v y ≤ ν y) (E : Y → Prop) :
    event v E ≤ event ν E ∧ event v E ≤ (∑ y, v y) :=
  ⟨sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hv y).2 (flag_bounds _).1,
    sum_le_sum fun y _ => mul_le_of_le_one_right (hv y).1 (flag_bounds _).2⟩

theorem probe_allow {u : X → ℝ} {v : Y → ℝ} (hu : ∀ x, 0 ≤ u x)
    (hv : ∀ y, 0 ≤ v y ∧ v y ≤ ν y) (ha : 0 < a) (Z : Prop) (E : Y → Prop)
    (ht : ¬Z → a ≤ (∑ x, u x) → 0 < (∑ y, v y) → event ν E ≤ 4*a) :
    volume (tensor u v) (fun z => flag (E z.2)) ≤
      volume (tensor u v) (fun _ => flag Z + a*(∑ x, u x)⁻¹ + (4*a)*(∑ y, v y)⁻¹) := by
  have h₁ : 0 ≤ ∑ x, u x := sum_nonneg fun x _ => hu x
  have h₂ : 0 ≤ ∑ y, v y := sum_nonneg fun y _ => (hv y).1
  rw [vol_product,vol_product]
  simp only [volume,← sum_mul]
  by_cases hx : (∑ x, u x) = 0
  · rw [hx,zero_mul,zero_mul]
  have h₃ := h₁.lt_of_ne (Ne.symm hx)
  apply mul_le_mul_of_nonneg_left _ h₁
  obtain ⟨he,he'⟩ := sub_event hv E
  have hg : 0 ≤ flag Z := (flag_bounds Z).1
  by_cases hy : (∑ y, v y) = 0
  · rw [hy,zero_mul]
    exact he'.trans_eq hy
  have h₄ := h₂.lt_of_ne (Ne.symm hy)
  by_cases hz : Z
  · refine he'.trans (le_mul_of_one_le_right h₂ ?_)
    rw [show flag Z = 1 by simp [flag,hz]]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  by_cases hb : a ≤ ∑ x, u x
  · refine (he.trans (ht hz hb h₄)).trans ?_
    rw [mul_add,mul_left_comm _ (4*a),mul_inv_cancel₀ hy,mul_one]
    exact le_add_of_nonneg_left (by positivity)
  refine he'.trans (le_mul_of_one_le_right h₂ ?_)
  have h₅ : 1 ≤ a * (∑ x, u x)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ h₃,one_mul]
    exact (lt_of_not_ge hb).le
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hg h₅) (by positivity)
end V2

#print axioms V2.probe_allow
end
end RegularityTowerHeight
