import Papers.RegularityTowerHeight.ListSelection

/- v2 §4.2. Thin a selector by a factor depending only on the class and old label. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X H T : Type*} [Fintype X] {s : ℕ}
  {μ : X → ℝ} {P : SitePrediction μ (Fin s)}

theorem group_pos (A : Selection P) (L : X → H) (i h) :
    0 ≤ groupMass (A.atom i) L h :=
  sum_nonneg fun x _ => mul_nonneg (A.atom_pos i x) (flag_bounds _).1

theorem group_sum [Fintype H] (A : Selection P) (L : X → H) (i) :
    ∑ h, groupMass (A.atom i) L h = A.mass i := by
  simp only [groupMass,volume,Selection.mass]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp [flag]

theorem group_proj (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (L : X → T) (f : T → H) (t : T) :
    groupMass w L t ≤ groupMass w (fun x => f (L x)) (f t) :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (flag_le (congrArg f)) (hw x)

variable (A : Selection P) (L : X → H) (w : P.part.Label → H → ℝ) (hw : ∀ i, Bounded (w i))

def trim (hw : ∀ i, Bounded (w i)) : Selection P where
  test i x := A.test i x * w i (L x)
  range i x := ⟨mul_nonneg (A.range i x).1 (hw i _).1,
    (mul_le_of_le_one_right (A.range i x).1 (hw i _).2).trans (A.range i x).2⟩
  support i x h := A.support i x (left_ne_zero_of_mul h)

theorem trim_old (i h) :
    groupMass ((trim A L w hw).atom i) L h = groupMass (A.atom i) L h * w i h := by
  simp only [groupMass,volume,Selection.atom,trim,sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases he : L x = h <;> simp [flag,he,mul_assoc]

theorem trim_le (M : X → T) (i t) :
    groupMass ((trim A L w hw).atom i) M t ≤ groupMass (A.atom i) M t := by
  apply sum_le_sum
  intro x _
  refine mul_le_mul_of_nonneg_right ?_ (flag_bounds _).1
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (A.range i x).1 (hw i _).2)
    ((P.part.conditional i).pos _)

theorem trim_support (i x) (hx : (trim A L w hw).atom i x ≠ 0) :
    A.atom i x ≠ 0 ∧ w i (L x) ≠ 0 := by
  rw [show (trim A L w hw).atom i x = A.atom i x * w i (L x) by
    simp [trim,Selection.atom,mul_assoc]] at hx
  exact ⟨left_ne_zero_of_mul hx,right_ne_zero_of_mul hx⟩
end V2

#print axioms V2.trim_old
#print axioms V2.trim_le
#print axioms V2.trim_support
#print axioms V2.group_sum
end
end RegularityTowerHeight
