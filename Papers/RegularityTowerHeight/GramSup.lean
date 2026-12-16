import Papers.RegularityTowerHeight.TestTensor

/- v2 (2.3). No measurable choice or compactness is needed for the separate suprema. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {I : Type*} (f : I → Set ℝ)

/-- Pass from a simultaneous estimate for one choice at every index to
a sum of suprema. Only the independent selection of the tests is used. -/
theorem sum_sup (hne : ∀ i, (f i).Nonempty) (s : Finset I) (B : ℝ)
    (h : ∀ r : I → ℝ, (∀ i, r i ∈ f i) → ∑ i ∈ s, r i ≤ B) :
    ∑ i ∈ s, sSup (f i) ≤ B := by
  induction s using Finset.induction_on generalizing B with
  | empty =>
    choose r hr using hne
    simpa using h r hr
  | @insert a s ha ih =>
    rw [sum_insert ha,← le_sub_iff_add_le]
    refine csSup_le (hne a) ?_
    intro x hx
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply ih
    intro r hr
    have hh := h (Function.update r a x) (by
      intro i
      by_cases he : i = a
      · subst i;rw [Function.update_self];exact hx
      simpa [he] using hr i)
    rw [sum_insert ha,Function.update_self] at hh
    rw [le_sub_iff_add_le',← show ∑ i ∈ s, Function.update r a x i = ∑ i ∈ s, r i by
      exact sum_congr rfl fun i hi => Function.update_of_ne (show i ≠ a by
        intro e; exact ha (e ▸ hi)) _ _]
    exact hh
end V2

#print axioms V2.sum_sup
end
end RegularityTowerHeight
