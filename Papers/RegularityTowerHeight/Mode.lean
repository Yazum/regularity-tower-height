import Papers.RegularityTowerHeight.FiniteEvents
import Papers.RegularityTowerHeight.InitialWords

/- v2 §3.1. Pick a mode in each class. Bound two-word disagreement by the masses on opposite bits. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X J : Type*} [Fintype X] {μ : X → ℝ} {ℓ : ℕ}
    (T : WordTable J ℓ (1/2) (1/2)) (E : X → Prop) (d : X → J)

def bitAt (k : Fin ℓ) (b : Bool) (x : X) :=
  E x ∧ T.entry (d x) k = if b then 1 else 0

omit [Fintype X] in
theorem crossing (x y : X) (k : Fin ℓ) :
    flag (E x) * (flag (E y) * |T.entry (d x) k - T.entry (d y) k|) =
      flag (bitAt T E d k false x) * flag (bitAt T E d k true y) +
      flag (bitAt T E d k true x) * flag (bitAt T E d k false y) := by
  by_cases hx : E x
  · by_cases hy : E y
    · by_cases tx : k ∈ T.row (d x) <;> by_cases ty : k ∈ T.row (d y) <;>
        norm_num [flag,bitAt,WordTable.entry,hx,hy,tx,ty]
    simp [flag,bitAt,hy]
  simp [flag,bitAt,hx]

theorem most_frequent [Fintype J] [Nonempty J] (μ : X → ℝ) :
    ∃ j : J, ∀ i, event μ (fun x => E x ∧ d x = i) ≤ event μ (fun x => E x ∧ d x = j) := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ
    (fun i => event μ (fun x => E x ∧ d x = i)) univ_nonempty
  exact ⟨j,fun i => hj i (mem_univ i)⟩

theorem compare_word (hm : Law μ) {j : J}
    (hj : ∀ i, event μ (fun x => E x ∧ d x = i) ≤ event μ (fun x => E x ∧ d x = j))
    (x : X) :
    flag (E x) * ((ℓ:ℝ)/4 * event μ (fun y => E y ∧ d y ≠ j)) ≤
      ∑ k, (flag (bitAt T E d k false x) * event μ (bitAt T E d k true) +
        flag (bitAt T E d k true x) * event μ (bitAt T E d k false)) := by
  have h0 : event μ (fun y => E y ∧ d y ≠ j) ≤ event μ (fun y => E y ∧ d y ≠ d x) := by
    linarith only [hj (d x),event_cases μ E (fun y => d y = j),
      event_cases μ E (fun y => d y = d x)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 (by positivity))
    (flag_bounds (E x)).1).trans ?_
  unfold event
  simp_rw [← vol_smul,← vol_add,← vol_sum]
  refine hm.mono fun y => ?_
  simp_rw [← crossing,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (flag_bounds _).1
  by_cases h : E y ∧ d y ≠ d x
  · rw [show flag (E y ∧ d y ≠ d x) = 1 by simp [flag,h],show flag (E y) = 1 by simp [flag,h.1],
      mul_one,one_mul]
    exact word_distance T (Ne.symm h.2)
  rw [show flag (E y ∧ d y ≠ d x) = 0 by simp [flag,h],mul_zero]
  exact mul_nonneg (flag_bounds _).1 (sum_nonneg fun _ _ => abs_nonneg _)

theorem mode_error (hm : Law μ) {j : J}
    (hj : ∀ i, event μ (fun x => E x ∧ d x = i) ≤ event μ (fun x => E x ∧ d x = j)) :
    (ℓ:ℝ) * event μ (fun x => E x ∧ d x ≠ j) ≤
      8 * ∑ k, min (event μ (bitAt T E d k false)) (event μ (bitAt T E d k true)) := by
  have hn (k : Fin ℓ) (b : Bool) : 0 ≤ event μ (bitAt T E d k b) :=
    (hm.event_bounds _).1
  have hu (k : Fin ℓ) (b : Bool) : event μ (bitAt T E d k b) ≤ event μ E :=
    hm.event_mono fun _ h => h.1
  by_cases hz : event μ E = 0
  · have h := hm.event_mono (E := fun x => E x ∧ d x ≠ j) (F := E) (fun _ h => h.1)
    have hw := le_antisymm (h.trans_eq hz) (hm.event_bounds _).1
    rw [hw,mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun k _ => le_min (hn k _) (hn k _))
  have h := hm.mono (compare_word T E d hm hj)
  have he (f : X → ℝ) (c : ℝ) : volume μ (fun x => f x*c) = volume μ f * c := by
    simp only [volume,← mul_assoc,← sum_mul]
  rw [he,vol_sum] at h
  simp_rw [vol_add,he] at h
  apply le_of_mul_le_mul_left _ ((hm.event_bounds E).1.lt_of_ne (Ne.symm hz))
  have hle (k : Fin ℓ) : event μ (bitAt T E d k false)*event μ (bitAt T E d k true) +
      event μ (bitAt T E d k true)*event μ (bitAt T E d k false) ≤
      2 * event μ E * min (event μ (bitAt T E d k false)) (event μ (bitAt T E d k true)) := by
    rcases le_total (event μ (bitAt T E d k false)) (event μ (bitAt T E d k true)) with hh|hh
    · rw [min_eq_left hh]
      linarith only [mul_le_mul_of_nonneg_right (hu k true) (hn k false)]
    rw [min_eq_right hh]
    linarith only [mul_le_mul_of_nonneg_right (hu k false) (hn k true)]
  have ht := sum_le_sum (s := univ) (fun k _ => hle k)
  rw [← mul_sum] at ht
  unfold event at *
  linarith only [h,ht]
end V2

#print axioms V2.most_frequent
#print axioms V2.compare_word
#print axioms V2.mode_error
end
end RegularityTowerHeight
