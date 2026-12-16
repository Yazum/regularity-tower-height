import Papers.RegularityTowerHeight.Transfer

/- Endpoint maximization for fractional tests of a finite matrix. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {α β : Type*}

theorem extremize (s : Finset α) (w f : α → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    ∃ a ⊆ s, (∑ i ∈ s, w i * f i) ≤ ∑ i ∈ a, f i := by
  refine ⟨s.filter (fun i => 0 < f i), filter_subset _ _, ?_⟩
  rw [sum_filter]
  refine sum_le_sum fun i hi => ?_
  split
  · exact mul_le_of_le_one_left (by positivity) (hw i hi).2
  · exact mul_nonpos_of_nonneg_of_nonpos (hw i hi).1 (le_of_not_gt ‹¬0 < f i›)

theorem extreme_rectangle (s : Finset α) (t : Finset β) (D : α → β → ℝ)
    (w : α → ℝ) (v : β → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1)
    (hv : ∀ j ∈ t, 0 ≤ v j ∧ v j ≤ 1) :
    ∃ a ⊆ s, ∃ b ⊆ t, rect s t D w v ≤ ∑ i ∈ a, ∑ j ∈ b, D i j := by
  obtain ⟨a,ha,h₁⟩ := extremize s w (fun i => ∑ j ∈ t, v j * D i j) hw
  obtain ⟨b,hb,h₂⟩ := extremize t v (fun j => ∑ i ∈ a, D i j) hv
  refine ⟨a,ha,b,hb,h₁.trans ?_⟩
  conv at h₂ => rhs; rw [sum_comm]
  rw [sum_comm]
  simp_rw [← mul_sum]
  exact h₂

theorem rect_difference (s : Finset α) (t : Finset β) (D E : α → β → ℝ)
    (w : α → ℝ) (v : β → ℝ) :
    rect s t (fun i j => D i j - E i j) w v = rect s t D w v - rect s t E w v := by
  simp only [rect,mul_sub,sum_sub_distrib]

theorem close_of_rectangles {n : ℕ} {D E : Table n} {ξ : ℝ}
    (h : ∀ a b : Finset (Fin n), |∑ i ∈ a, ∑ j ∈ b, (D i j - E i j)| ≤ ξ*(n : ℝ)^2) :
    Close D E ξ := by
  intro s t w v hw hv
  obtain ⟨a,_,b,_,hu⟩ := extreme_rectangle s t (fun i j => D i j - E i j) w v hw hv
  obtain ⟨c,_,d,_,hl⟩ := extreme_rectangle s t (fun i j => E i j - D i j) w v hw hv
  rw [rect_difference] at hu hl
  have hneg := abs_le.mp (h c d)
  simp only [sum_sub_distrib] at hl hneg
  exact abs_le.mpr ⟨by linarith only [hl,hneg.1],hu.trans (abs_le.mp (h a b)).2⟩

#print axioms close_of_rectangles
end
end RegularityTowerHeight
