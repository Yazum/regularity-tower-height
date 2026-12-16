import Papers.RegularityTowerHeight.RestrictEvent

/- §3.3. Two fixed row sets. Testing the signed difference directly costs at most two exceptional tails. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
    {a ε : ℝ} {W : X × Y → ℝ} {E A : X → Prop} {F : Y → Prop}

theorem Room.event_means (hr : Room W a a ε μ ν)
    (hm : Law μ) (hn : Law ν) (ha : 0 < a) :
    ∃ c, (0 ≤ c ∧ c ≤ 1) ∧ ∀ (E : X → Prop) (F : Y → Prop), a ≤ event μ E → a ≤ event ν F →
    |volume (givenEvent ν F) (rowMean μ W E) - c| ≤ ε := by
  obtain ⟨c,hc,h⟩ := hr.test_bound hm hn
  refine ⟨c,hc,fun E F he hf => ?_⟩
  have hu := h (fun x => flag (E x)) (fun y => flag (F y))
    (fun _ => flag_bounds _) (fun _ => flag_bounds _) he hf
  rw [integral_sub,restricted_mean hm hn,integral_const] at hu
  change |event μ E * event ν F * _ - c * (event μ E * event ν F)| ≤
    ε * (event μ E * event ν F) at hu
  have hp := mul_pos (ha.trans_le he) (ha.trans_le hf)
  rw [mul_comm c,← mul_sub,abs_mul,abs_of_pos hp,mul_comm ε] at hu
  exact le_of_mul_le_mul_left hu hp

theorem Law.strict (hm : Law μ) {f : X → ℝ} {c : ℝ}
    (h : ∀ x, μ x ≠ 0 → c < f x) : c < volume μ f := by
  have hx : ∃ x, μ x ≠ 0 := by
    by_contra! hz
    have he := hm.total
    simp [hz] at he
  obtain ⟨x,hx⟩ := hx
  calc
    c = volume μ (fun _ => c) := (hm.const _).symm
    _ < _ := by
      refine sum_lt_sum (fun i _ => ?_) ⟨x,mem_univ _,?_⟩
      · by_cases hi : μ i = 0
        · simp [hi]
        exact mul_le_mul_of_nonneg_left (h i hi).le (hm.pos _)
      · exact mul_lt_mul_of_pos_left (h _ hx) ((hm.pos _).lt_of_ne (Ne.symm hx))

theorem Room.deviation (hr : Room W a a ε μ ν) (hm : Law μ) (hn : Law ν)
    (ha : 0 < a) (he : 0 ≤ ε) (hE : a ≤ event μ E) (hA : a ≤ event μ A) :
    event ν (fun y => 4*ε < |rowMean μ W E y - rowMean μ W A y|) ≤ 2*a := by
  obtain ⟨c,_,ht⟩ := hr.event_means hm hn ha
  have side (e f : X → Prop) (h1 : a ≤ event μ e) (h2 : a ≤ event μ f) :
      event ν (fun y => 4*ε < rowMean μ W e y - rowMean μ W f y) ≤ a := by
    let U := fun y => 4*ε < rowMean μ W e y - rowMean μ W f y
    by_contra! hu
    have hU : a < event ν U := hu
    have hk : 4*ε < volume (givenEvent ν U) (fun y => rowMean μ W e y - rowMean μ W f y) :=
      (given_law hn (ha.trans hU)).strict (fun y hy => given_support (μ := ν) (E := U) (x := y) hy)
    rw [vol_sub] at hk
    linarith only [hk,he,abs_le.mp (ht e U h1 hU.le),abs_le.mp (ht f U h2 hU.le)]
  rw [two_mul]
  refine (hn.event_union ?_).trans (add_le_add (side E A hE hA) (side A E hA hE))
  intro y hy
  rcases lt_abs.mp hy with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

#print axioms Room.event_means
#print axioms Law.strict
#print axioms Room.deviation
end
end RegularityTowerHeight
