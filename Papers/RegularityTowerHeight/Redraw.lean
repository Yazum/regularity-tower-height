import Papers.RegularityTowerHeight.Selector
import Papers.RegularityTowerHeight.RestrictEvent
import Papers.RegularityTowerHeight.EntryChange

/- v2 §3.4. Repeating a point, selecting again and redrawing from the whole slice. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] {s : ℕ} {μ : X → ℝ} {P : SitePrediction μ (Fin s)}
  (A : Selection P)

/-- A second draw may be a subprobability. The bound on the second marginal
is after summing out the first point with its selector. -/
structure Redraw (A : Selection P) where
  kernel : P.part.Label → X → X → ℝ
  pos : ∀ i x y, 0 ≤ kernel i x y
  total : ∀ i x, ∑ y, kernel i x y ≤ 1
  marginal : ∀ i y, ∑ x, A.atom i x * kernel i x y ≤
    P.part.post i y * flag (P.slice i y)

namespace Selection

def repeatPoint : Redraw A where
  kernel := fun _ x y => flag (x = y)
  pos := fun _ _ _ => (flag_bounds _).1
  total := by intros;simp [flag]
  marginal := by
    intro i y
    simpa [flag] using A.atom_slice i y

def reselect : Redraw A where
  kernel := fun i _ => A.atom i
  pos := fun i _ => A.atom_pos i
  total := fun i _ => (A.mass_range i).2
  marginal := by
    intro i y
    rw [← sum_mul]
    exact (mul_le_of_le_one_left (A.atom_pos i y) (A.mass_range i).2).trans (A.atom_slice i y)

def inSlice : Redraw A where
  kernel := fun i _ => givenEvent (P.part.post i) (P.slice i)
  pos := fun i _ _ => div_nonneg (mul_nonneg ((P.part.conditional i).pos _) (flag_bounds _).1)
    ((P.part.conditional i).event_bounds _).1
  total := by
    intro i x
    by_cases h : event (P.part.post i) (P.slice i) = 0
    · simp [givenEvent,h]
    exact (given_law (P.part.conditional i)
      (((P.part.conditional i).event_bounds _).1.lt_of_ne (Ne.symm h))).total.le
  marginal := by
    intro i y
    rw [← sum_mul,← given_mul (P.part.conditional i)]
    exact mul_le_mul_of_nonneg_right (A.mass_slice i)
      (div_nonneg (mul_nonneg ((P.part.conditional i).pos _) (flag_bounds _).1)
        ((P.part.conditional i).event_bounds _).1)

end Selection

namespace Redraw
variable {A} (R : Redraw A)

def joint (z : P.part.Label × X × X) := Selection.weight P z.1 *
    (A.atom z.1 z.2.1 * R.kernel z.1 z.2.1 z.2.2)

theorem joint_pos (z) : 0 ≤ R.joint z :=
  mul_nonneg (Selection.weight_pos _ _) (mul_nonneg (A.atom_pos _ _) (R.pos _ _ _))

theorem marginal_test (i : P.part.Label) (b : Bool) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x, ∑ y, A.atom i x * R.kernel i x y * f (pick b (x,y))) ≤
      volume (P.part.post i) (fun x => flag (P.slice i x) * f x) := by
  cases b
  · refine sum_le_sum fun x _ => ?_
    simp only [pick,Bool.false_eq_true,if_false,← sum_mul,← mul_sum]
    rw [← mul_assoc (P.part.post i x)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (A.atom_pos i x) (R.total i x)).trans (A.atom_slice i x)) (hf x)
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  simp only [pick,if_true,← sum_mul]
  rw [← mul_assoc (P.part.post i y)]
  exact mul_le_mul_of_nonneg_right (R.marginal i y) (hf y)

end Redraw
end V2

#print axioms V2.Selection.repeatPoint
#print axioms V2.Selection.reselect
#print axioms V2.Selection.inSlice
#print axioms V2.Redraw.marginal_test
end
end RegularityTowerHeight
