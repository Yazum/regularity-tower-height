import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/- Finite conditional expectations for U3–U5. Each cell has at least one
point. A refinement may use different local codes in different old cells. -/
namespace RegularityTowerHeight
open Finset
noncomputable section

abbrev Cells (X : Type*) [Fintype X] [DecidableEq X] :=
  Finpartition (univ : Finset X)

variable {X Y A : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def Finer (Q P : Cells X) := ∀ ⦃x y⦄, Q.part x = Q.part y → P.part x = P.part y

theorem Finer.refl (P : Cells X) : Finer P P := fun _ _ h => h

theorem Finer.trans {P Q R : Cells X} (h : Finer R Q) (g : Finer Q P) :
    Finer R P := fun _ _ he => g (h he)

def label (P : Cells X) (x : X) : P.parts := ⟨P.part x, P.part_mem.mpr (mem_univ x)⟩

theorem same_label {P : Cells X} {x y : X} : label P x = label P y ↔ P.part x = P.part y :=
  Subtype.ext_iff

theorem label_surj (P : Cells X) (u : P.parts) : ∃ x, label P x = u := by
  obtain ⟨x,hx⟩ := P.nonempty_of_mem_parts u.property
  exact ⟨x,Subtype.ext (P.part_eq_of_mem u.property hx)⟩

def splitBy [DecidableEq A] (f : X → A) : Cells X :=
  Finpartition.ofSetoid (Setoid.ker f)

theorem split_mem [DecidableEq A] (f : X → A) (x y : X) :
    y ∈ (splitBy f).part x ↔ f x = f y :=
  Finpartition.mem_part_ofSetoid_iff_rel

theorem split_eq [DecidableEq A] (f : X → A) (x y : X) :
    (splitBy f).part x = (splitBy f).part y ↔ f x = f y := by
  rw [← (splitBy f).mem_part_iff_part_eq_part (mem_univ x) (mem_univ y),
    split_mem,eq_comm]

theorem split_size [Fintype A] [DecidableEq A] (f : X → A) :
    (splitBy f).parts.card ≤ Fintype.card A := by
  let g := fun a => univ.filter fun x => a = f x
  have h : (splitBy f).parts ⊆ univ.image g := by
    intro u hu
    obtain ⟨x,hx⟩ := (splitBy f).nonempty_of_mem_parts hu
    refine mem_image.mpr ⟨f x,mem_univ _,?_⟩
    rw [← (splitBy f).part_eq_of_mem hu hx]
    ext y
    simp [g,split_mem]
  exact (card_le_card h).trans (card_image_le.trans (by rw [card_univ]))

def refineBy [DecidableEq A] (P : Cells X) (f : X → A) :=
  splitBy fun x => (label P x, f x)

theorem refine_eq [DecidableEq A] (P : Cells X) (f : X → A) (x y : X) :
    (refineBy P f).part x = (refineBy P f).part y ↔ P.part x = P.part y ∧ f x = f y := by
  rw [refineBy,split_eq,Prod.mk.injEq,same_label]

theorem refine_finer [DecidableEq A] (P : Cells X) (f : X → A) : Finer (refineBy P f) P :=
  fun x y h => ((refine_eq P f x y).mp h).1

theorem refine_size [Fintype A] [DecidableEq A] (P : Cells X) (f : X → A) :
    (refineBy P f).parts.card ≤ P.parts.card * Fintype.card A := by
  refine (split_size (fun x => (label P x,f x))).trans_eq ?_
  rw [Fintype.card_prod,Fintype.card_coe]

def blocks (P : Cells X) (Q : Cells Y) : Cells (X × Y) :=
  splitBy fun z : X × Y => (P.part z.1, Q.part z.2)

theorem blocks_eq (P : Cells X) (Q : Cells Y) (x y : X × Y) :
    (blocks P Q).part x = (blocks P Q).part y ↔
    P.part x.1 = P.part y.1 ∧ Q.part x.2 = Q.part y.2 := by
  rw [blocks,split_eq,Prod.mk.injEq]

theorem blocks_part (P : Cells X) (Q : Cells Y) (z : X × Y) :
    (blocks P Q).part z = P.part z.1 ×ˢ Q.part z.2 := by
  ext x
  rw [(blocks P Q).mem_part_iff_part_eq_part (mem_univ _) (mem_univ _),
    blocks_eq,mem_product,P.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _),
    Q.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)]

theorem Finer.blocks {P P' : Cells X} {Q Q' : Cells Y} (h : Finer P' P) (g : Finer Q' Q) :
    Finer (RegularityTowerHeight.blocks P' Q') (RegularityTowerHeight.blocks P Q) := by
  intro x y hxy
  obtain ⟨hx,hy⟩ := (blocks_eq _ _ _ _).mp hxy
  exact (blocks_eq _ _ _ _).mpr ⟨h hx,g hy⟩

theorem sum_cells (P : Cells X) (f : X → ℝ) :
    (∑ x, f x) = ∑ u ∈ P.parts, ∑ x ∈ u, f x := by
  have h := sum_biUnion (f := f) (t := id) P.supIndep.pairwiseDisjoint
  rw [P.biUnion_parts] at h
  exact h

def constantOn (P : Cells X) (f : X → ℝ) :=
  ∀ ⦃x y⦄, P.part x = P.part y → f x = f y

def average (s : Finset X) (f : X → ℝ) := (∑ x ∈ s, f x) / s.card
def project (P : Cells X) (f : X → ℝ) (x : X) := average (P.part x) f

theorem project_const (P : Cells X) (f : X → ℝ) : constantOn P (project P f) :=
  fun _ _ h => congrArg (fun s => average s f) h

theorem constantOn.finer {P Q : Cells X} {f : X → ℝ}
    (h : constantOn P f) (g : Finer Q P) : constantOn Q f :=
  fun _ _ e => h (g e)

theorem project_test (P : Cells X) (f g : X → ℝ) (hg : constantOn P g) :
    (∑ x, project P f x * g x) = ∑ x, f x * g x := by
  rw [sum_cells P, sum_cells P (fun x => f x * g x)]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨y,hy⟩ := P.nonempty_of_mem_parts hu
  have hc : (u.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨y,hy⟩).ne'
  have he (x : X) (hx : x ∈ u) : g x = g y :=
    hg ((P.part_eq_of_mem hu hx).trans (P.part_eq_of_mem hu hy).symm)
  calc
    _ = ∑ _x ∈ u, average u f * g y := sum_congr rfl fun x hx => by
      rw [project,P.part_eq_of_mem hu hx,he x hx]
    _ = (∑ x ∈ u, f x) * g y := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc,average,mul_div_cancel₀ _ hc]
    _ = _ := by
      rw [sum_mul]
      exact sum_congr rfl fun x hx => by rw [he x hx]

#print axioms refine_size
#print axioms project_test
end
end RegularityTowerHeight
