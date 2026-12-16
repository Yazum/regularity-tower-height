import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- L6, line 166. Push mass towards the larger linear coefficient until
one coordinate is integral. This is the extremal argument applied to
one signed inequality at a time. -/
namespace RegularityTowerHeight
open Finset

variable {α β : Type*}

/-- The maximum needed for a fixed linear functional can be witnessed
with at most one fractional coordinate. The mass stays exactly fixed. -/
theorem compress (s : Finset α) (w f : α → ℝ) (hne : s.Nonempty)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    ∃ t ⊆ s, ∃ j ∈ s, j ∉ t ∧ ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      (∑ i ∈ s, w i) = (t.card : ℝ) + r ∧
      (∑ i ∈ s, w i * f i) ≤ ∑ i ∈ t, f i + r * f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    obtain ⟨ha₀, ha₁⟩ := hw a (mem_insert_self _ _)
    by_cases hs : s.Nonempty
    · obtain ⟨t,ht,j,hj,hjt,r,hr₀,hr₁,hm,hf⟩ :=
        ih hs fun i hi => hw i (mem_insert_of_mem hi)
      have hat : a ∉ t := fun h => ha (ht h)
      have hja : j ≠ a := by rintro rfl; exact ha hj
      have hts := ht.trans (subset_insert a s)
      rw [sum_insert ha, sum_insert ha, hm]
      rcases le_total (w a + r) 1 with hu | hu
      · rcases le_total (f a) (f j) with h | h
        · refine ⟨t,hts,j,mem_insert_of_mem hj,hjt,w a+r,add_nonneg ha₀ hr₀,hu,by ring,?_⟩
          linarith only [hf, mul_le_mul_of_nonneg_left h ha₀]
        · refine ⟨t,hts,a,mem_insert_self _ _,hat,w a+r,add_nonneg ha₀ hr₀,hu,by ring,?_⟩
          linarith only [hf, mul_le_mul_of_nonneg_left h hr₀]
      · have hrem : 0 ≤ w a + r - 1 := sub_nonneg.mpr hu
        have hcap : w a + r - 1 ≤ 1 := by linarith
        rcases le_total (f a) (f j) with h | h
        · refine ⟨insert j t, insert_subset (mem_insert_of_mem hj) hts, a, mem_insert_self _ _,
            by simp [Ne.symm hja,hat], w a+r-1,hrem,hcap,?_,?_⟩
          · rw [card_insert_of_notMem hjt, Nat.cast_add, Nat.cast_one]
            ring
          · rw [sum_insert hjt]
            linarith only [hf, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr₁)]
        · refine ⟨insert a t, insert_subset (mem_insert_self _ _) hts, j, mem_insert_of_mem hj,
            by simp [hja,hjt], w a+r-1,hrem,hcap,?_,?_⟩
          · rw [card_insert_of_notMem hat, Nat.cast_add, Nat.cast_one]
            ring
          · rw [sum_insert hat]
            linarith only [hf, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha₁)]
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨∅, empty_subset _, a, by simp, by simp, w a, ha₀, ha₁, by simp, by simp⟩

/-- Both roundings of the last coordinate pass the ordinary test.
The hypothesis concerns the linear numerator, without division by a random size. -/
theorem round_le (s : Finset α) (f w : α → ℝ) {k : ℝ}
    (hne : s.Nonempty) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1)
    (hm : k + 1 ≤ ∑ i ∈ s, w i)
    (test : ∀ t ⊆ s, k ≤ (t.card : ℝ) → ∑ i ∈ t, f i ≤ 0) :
    ∑ i ∈ s, w i * f i ≤ 0 := by
  classical
  obtain ⟨t,ht,j,hj,hjt,r,hr₀,hr₁,hsize,hf⟩ := compress s w f hne hw
  have hlo : k ≤ (t.card : ℝ) := by linarith
  have h0 := test t ht hlo
  have h1 := test (insert j t) (insert_subset hj ht) (by
    rw [card_insert_of_notMem hjt, Nat.cast_add, Nat.cast_one]
    linarith)
  rw [sum_insert hjt] at h1
  apply hf.trans
  linarith only [mul_nonpos_of_nonneg_of_nonpos hr₀ h1,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr₁) h0]

theorem round_rectangle (s : Finset α) (t : Finset β)
    (D : α → β → ℝ) (w : α → ℝ) (v : β → ℝ) {k l : ℝ}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (hv : ∀ j ∈ t, 0 ≤ v j ∧ v j ≤ 1)
    (hm : k + 1 ≤ ∑ i ∈ s, w i) (hn : l + 1 ≤ ∑ j ∈ t, v j)
    (test : ∀ a ⊆ s, ∀ b ⊆ t, k ≤ (a.card : ℝ) → l ≤ (b.card : ℝ) →
      ∑ i ∈ a, ∑ j ∈ b, D i j ≤ 0) :
    ∑ i ∈ s, w i * ∑ j ∈ t, v j * D i j ≤ 0 := by
  refine round_le s (fun i => ∑ j ∈ t, v j * D i j) w hs hw hm ?_
  intro a ha hka
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine round_le t (fun j => ∑ i ∈ a, D i j) v ht hv hn ?_
  intro b hb hlb
  rw [sum_comm]
  exact test a ha b hb hka hlb

#print axioms compress
#print axioms round_le
#print axioms round_rectangle
end RegularityTowerHeight
