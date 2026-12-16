import Papers.RegularityTowerHeight.OneSided

/- v2 §2.1. Coarsen for a fixed residual, and exchange axes for the alternating iteration. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] [DecidableEq X]
    {P Q R : Cells X} {W : X × X → ℝ} {ξ : ℝ}

def parent (P R : Cells X) (i : R.parts) := label P (label_surj R i).choose

theorem parent_label (hf : Finer R P) (x : X) : parent P R (label R x) = label P x :=
  same_label.mpr (hf (same_label.mp (label_surj R (label R x)).choose_spec))

variable {S : Cells X}

def pullWitness (R S : Cells X) (w : Witness P Q) : Witness R S where
  row i j := w.row (parent P R i) (parent Q S j)
  col i j := w.col (parent P R i) (parent Q S j)
  sign i j := w.sign (parent P R i) (parent Q S j)
  bound _ _ := w.bound _ _

theorem coarsen (h : LocalCut R S W ξ) (hr : Finer R P) (hs : Finer S Q) :
    LocalCut P Q W ξ := by
  intro w
  have he : (pullWitness R S w).read = w.read := by
    funext z
    simp only [Witness.read,pullWitness,parent_label hr,parent_label hs]
  rw [← he]
  exact h _

def flipKernel (W : X × X → ℝ) (z : X × X) := W z.swap

theorem swap_step (P Q : Cells X) (W : X × X → ℝ) (z : X × X) :
    step Q P (flipKernel W) z = step P Q W z.swap := by
  simp only [step,project,average,blocks_part,sum_product,card_product,flipKernel,
    Prod.fst_swap,Prod.snd_swap,Prod.swap_prod_mk]
  rw [sum_comm,mul_comm]

theorem swap_index (P Q : Cells X) (W : X × X → ℝ) :
    index (blocks Q P) (flipKernel W) = index (blocks P Q) W := by
  change squareAvg (step Q P (flipKernel W)) = squareAvg (step P Q W)
  unfold squareAvg pair dot
  simp_rw [swap_step]
  exact Equiv.sum_comp (Equiv.prodComm X X)
    (fun z => uniform (X × X) z * (step P Q W z * step P Q W z))

theorem swap_vertical (Q : Cells X) (W : X × X → ℝ) :
    vertical Q (flipKernel W) = index (blocks Q (points X)) W :=
  swap_index Q (points X) W
end V2

#print axioms V2.coarsen
#print axioms V2.swap_step
#print axioms V2.swap_index
#print axioms V2.swap_vertical
end
end RegularityTowerHeight
