import Papers.RegularityTowerHeight.OneSided
import Papers.RegularityTowerHeight.Chain
import Papers.RegularityTowerHeight.Posterior

/- v2 (2.1). Test a column residual against a signed level set of its row projection. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] [DecidableEq X]
    {P Q R : Cells X} {W : X × X → ℝ} {ξ : ℝ}

def horizontal (P : Cells X) (W : X × X → ℝ) := step P (points X) W

theorem horizontal_eq (P : Cells X) (W : X × X → ℝ) (x y) :
    horizontal P W (x,y) = average (P.part x) (fun t => W (t,y)) := by
  simp only [horizontal,step,project,average,blocks_part,points_cell,sum_product,
    sum_singleton,card_product,card_singleton,mul_one]

theorem commute (P Q : Cells X) (W : X × X → ℝ) :
    horizontal P (column Q W) = step P Q W := by
  funext ⟨x,y⟩
  rw [horizontal_eq,step_eq]

def gap (P Q : Cells X) (W : X × X → ℝ) (z : X × X) :=
  horizontal P W z - step P Q W z

theorem gap_project (P Q : Cells X) (W : X × X → ℝ) :
    project (blocks P (points X)) (fun z => W z - column Q W z) = gap P Q W := by
  funext z
  rw [project_sub]
  change horizontal P W z - horizontal P (column Q W) z = _
  rw [commute]
  rfl

theorem gap_bound (hw : Bounded W) (z : X × X) :
    |gap P Q W z| ≤ 1 := by
  have a := project_bounds (blocks P (points X)) W hw z
  have b := project_bounds (blocks P Q) W hw z
  rw [abs_le]
  unfold gap horizontal step
  constructor <;> linarith only [a,b]

theorem gap_constant :
    constantOn (blocks P (points X)) (gap P Q W) := by
  rw [← gap_project]
  exact project_const _ _

def chooseBox (P Q : Cells X) (E : X × X → Prop) (σ : ℝ) (hσ : |σ| ≤ 1) :
    Witness P Q where
  row := fun _ _ _ => true
  col := fun i _ y => decide (E ((label_surj P i).choose,y))
  sign := fun _ _ => σ
  bound := fun _ _ => hσ

theorem chooseBox_read (P Q : Cells X) (E : X × X → Prop) (σ : ℝ) (hσ : |σ| ≤ 1)
    (he : ∀ x x' y, P.part x' = P.part x → (E (x',y) ↔ E (x,y))) (z : X × X) :
    (chooseBox P Q E σ hσ).read z = if E z then σ else 0 := by
  rcases z with ⟨x,y⟩
  have ht := he x _ y (same_label.mp (label_surj P (label P x)).choose_spec)
  simp [Witness.read,chooseBox,ht]

theorem box_pair (h : clean P Q W ξ) (E : ℝ → Prop) (σ : ℝ) (hσ : |σ| ≤ 1) :
    pair (gap P Q W) (fun z => if E (gap P Q W z) then σ else 0) ≤ ξ := by
  let F := fun z => E (gap P Q W z)
  have hc : constantOn (blocks P (points X)) (gap P Q W) := gap_constant
  have hi : ∀ x x' y, P.part x' = P.part x → (F (x',y) ↔ F (x,y)) := by
    intro x x' y hh
    exact iff_of_eq (congrArg E (hc ((blocks_eq _ _ _ _).mpr ⟨hh,rfl⟩)))
  have he := h (chooseBox P Q F σ hσ)
  rw [show (chooseBox P Q F σ hσ).read = (fun z => if E (gap P Q W z) then σ else 0) from
    funext (chooseBox_read _ _ _ _ _ hi)] at he
  rw [← pair_project (blocks P (points X)) _ _ (by
    intro x y hxy
    exact congrArg (fun a => if E a then σ else 0) (hc hxy)),gap_project] at he
  exact he
end V2

#print axioms V2.gap_project
#print axioms V2.gap_bound
#print axioms V2.box_pair
end
end RegularityTowerHeight
