import Papers.RegularityTowerHeight.SplitLaw

/- §§3–4. Probabilities of events in the finite type model. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X J : Type*} [Fintype X] [Fintype J] {μ : X → ℝ}

def flag (p : Prop) : ℝ := if p then 1 else 0
def event (μ : X → ℝ) (E : X → Prop) := volume μ (fun x => flag (E x))

theorem flag_bounds (p : Prop) : 0 ≤ flag p ∧ flag p ≤ 1 := by
  unfold flag;split <;> norm_num

theorem flag_le {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · simp [flag,hp,h hp]
  simpa only [flag,if_neg hp] using (flag_bounds q).1

theorem flag_and (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
  by_cases hp : p <;> simp [flag,hp]

theorem flag_not (p : Prop) : flag (¬p) = 1 - flag p := by
  by_cases hp : p <;> simp [flag,hp]

theorem flag_union {p q r : Prop} (h : p → q ∨ r) : flag p ≤ flag q + flag r := by
  refine (flag_le h).trans ?_
  unfold flag
  split_ifs <;> norm_num
  tauto

theorem Law.event_bounds (h : Law μ) (E : X → Prop) :
    0 ≤ event μ E ∧ event μ E ≤ 1 :=
  ⟨volume_nonneg h.pos (fun _ => flag_bounds _),h.test_le (fun _ => flag_bounds _)⟩

theorem Law.event_mono (h : Law μ) {E F : X → Prop} (he : ∀ x, E x → F x) :
    event μ E ≤ event μ F := h.mono fun x => flag_le (he x)

theorem Law.event_union (h : Law μ) {E F G : X → Prop} (he : ∀ x, E x → F x ∨ G x) :
    event μ E ≤ event μ F + event μ G := by
  unfold event
  rw [← vol_add]
  exact h.mono fun x => flag_union (he x)

theorem event_by_label (μ : X → ℝ) (E : X → Prop) (f : X → J) :
    (∑ j, event μ (fun x => E x ∧ f x = j)) = event μ E := by
  simp only [event,volume,flag]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by by_cases h : E x <;> simp [h]

omit [Fintype J] in
theorem event_labels (μ : X → ℝ) (E : X → Prop) (f : X → J) (L : Finset J) :
    (∑ j ∈ L, event μ (fun x => E x ∧ f x = j)) =
      event μ (fun x => E x ∧ f x ∈ L) := by
  simp only [event,volume,flag]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by by_cases h : E x <;> simp [h]

theorem event_cases (μ : X → ℝ) (E F : X → Prop) :
    event μ (fun x => E x ∧ F x) + event μ (fun x => E x ∧ ¬F x) = event μ E := by
  unfold event
  rw [← vol_add]
  exact congrArg (volume μ) (funext fun x => by by_cases h : F x <;> simp [flag,h])

theorem SplitLaw.event_avg (P : SplitLaw μ) (E : X → Prop) :
    volume P.weight (fun i => event (P.post i) E) = event μ E :=
  P.average _

#print axioms event_by_label
#print axioms event_labels
#print axioms SplitLaw.event_avg
end
end RegularityTowerHeight
