import Papers.RegularityTowerHeight.ReverseEstimate
import Papers.RegularityTowerHeight.Coarsening

/- v2 (2.2) and §2.4. The lag between the two projections and the starting error in a common block. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] [DecidableEq X]
    {P Q R : Cells X} {W : X × X → ℝ} {ξ : ℝ}

theorem lag_energy (hb : Bounded W) (h : clean Q P (flipKernel W) ξ) :
    vertical Q W - index (blocks P Q) W ≤ 2*ξ := by
  have hh := reverse_energy h (fun z => hb z.swap)
  rw [swap_index,swap_index] at hh
  exact hh

theorem lag (hb : Bounded W) (h : clean Q P (flipKernel W) ξ) (hr : Finer R Q) :
    squareAvg (fun z => column R W z - step P R W z) ≤
      squareAvg (fun z => column R W z - step P Q W z) ∧
    squareAvg (fun z => column R W z - step P Q W z) ≤
      vertical R W - vertical Q W + 2*ξ := by
  have he := lag_energy hb h
  have hm := index_mono ((Finer.refl P).blocks hr) W
  unfold vertical at *
  unfold column step
  rw [index_diff ((points_finer P).blocks (Finer.refl R)) W,
    index_diff ((points_finer P).blocks hr) W]
  constructor <;> linarith only [he,hm]

theorem common_gap (hb : Bounded W) (hW : ∀ z, W z.swap = W z)
    (hf : Finer Q P) (hc : clean P Q W ξ) :
    vertical P W - index (blocks P P) W ≤ 2*ξ + (vertical Q W - vertical P W) := by
  have hr := reverse_energy hc hb
  have he : flipKernel W = W := funext hW
  have hh := swap_vertical P W
  rw [he] at hh
  have hx := index_le (blocks P (points X)) (fun z => column Q W z - column P W z)
  have hi : index (blocks P (points X)) (fun z => column Q W z - column P W z) =
      index (blocks P Q) W - index (blocks P P) W := by
    rw [← index_diff ((Finer.refl P).blocks hf) W]
    unfold index
    apply congrArg squareAvg
    funext z
    rw [project_sub]
    exact congrArg₂ (· - ·) (congrFun (commute P Q W) z) (congrFun (commute P P W) z)
  rw [hi] at hx
  have hy : squareAvg (fun z => column Q W z - column P W z) = vertical Q W - vertical P W :=
    index_diff ((Finer.refl _).blocks hf) W
  linarith only [hx,hr,hy,hh]
end V2

#print axioms V2.lag_energy
#print axioms V2.lag
#print axioms V2.common_gap
end
end RegularityTowerHeight
