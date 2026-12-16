import Papers.RegularityTowerHeight.Witness
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Field

/- U3. Quantize averages against each old column. Later cuts preserve
the diameter bound without any additional assignment of bin labels. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem points_cell (x : X) : (points X).part x = {x} := by
  ext y
  rw [(points X).mem_part_iff_part_eq_part (mem_univ _) (mem_univ _),points_eq,mem_singleton]

theorem column_eq (P : Cells X) (W : X × X → ℝ) (x y : X) :
    column P W (x,y) = average (P.part y) (fun t => W (x,t)) := by
  simp only [column,step,project,average,blocks_part,points_cell,sum_product,
    sum_singleton,card_product,card_singleton,one_mul]

theorem step_eq (Q P : Cells X) (W : X × X → ℝ) (x y : X) :
    step Q P W (x,y) = average (Q.part x) (fun t => column P W (t,y)) := by
  conv_rhs => simp only [column_eq,average,← sum_div]
  rw [step,project,average,blocks_part,sum_product,card_product,Nat.cast_mul,div_div,
    mul_comm ((P.part y).card : ℝ)]

def bins (ξ : ℝ) := ⌊1 / ξ⌋₊ + 1

def bin {ξ : ℝ} (hξ : 0 < ξ) (v : ℝ) (hv : v ≤ 1) : Fin (bins ξ) :=
  ⟨⌊v / ξ⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hv hξ.le))⟩

theorem bin_error {ξ u v : ℝ} (hξ : 0 < ξ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {hu' : u ≤ 1} {hv' : v ≤ 1} (h : bin hξ u hu' = bin hξ v hv') : |u-v| ≤ ξ := by
  have he : ⌊u / ξ⌋₊ = ⌊v / ξ⌋₊ := congrArg Fin.val h
  have h₁ := Nat.floor_le (div_nonneg hu hξ.le)
  have h₂ := Nat.floor_le (div_nonneg hv hξ.le)
  have h₃ := Nat.lt_floor_add_one (u/ξ)
  have h₄ := Nat.lt_floor_add_one (v/ξ)
  rw [he] at h₁ h₃
  have hd : |(u-v)/ξ| ≤ 1 := by rw [sub_div,abs_le]; constructor <;> linarith
  rwa [abs_div,abs_of_pos hξ,div_le_iff₀ hξ,one_mul] at hd

theorem bin_rows (P : Cells X) {W : X × X → ℝ} (hw : ∀ z, 0 ≤ W z ∧ W z ≤ 1)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ Q : Cells X, Finer Q P ∧ Q.parts.card ≤ P.parts.card * (bins ξ)^P.parts.card ∧
      ∀ R, Finer R Q → ∀ z, |column P W z - step R P W z| ≤ ξ := by
  choose rep hrep using label_surj P
  have hcol (x y : X) : 0 ≤ column P W (x,y) ∧ column P W (x,y) ≤ 1 :=
    project_bounds _ _ hw _
  let f := fun (x : X) (j : P.parts) =>
    bin hξ (column P W (x,rep j)) (hcol x (rep j)).2
  refine ⟨refineBy P f,refine_finer _ _,(refine_size P f).trans_eq ?_,?_⟩
  · rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
  intro R hR z
  obtain ⟨x,y⟩ := z
  have hrow (t : X) : column P W (t,rep (label P y)) = column P W (t,y) := by
    rw [column_eq,column_eq,same_label.mp (hrep _)]
  have hd (t : X) (ht : t ∈ R.part x) :
      column P W (x,y) - ξ ≤ column P W (t,y) ∧ column P W (t,y) ≤ column P W (x,y) + ξ := by
    have htx := (R.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).mp ht
    have hf := congrFun ((refine_eq P f t x).mp (hR htx)).2 (label P y)
    have h := bin_error hξ (hcol t (rep (label P y))).1 (hcol x (rep (label P y))).1 hf
    rw [hrow,hrow,abs_le] at h
    constructor <;> linarith
  have hb := average_bounds (R.part x) ⟨x,R.mem_part (mem_univ x)⟩
    (fun t => column P W (t,y)) hd
  rw [step_eq,abs_le]
  constructor <;> linarith

#print axioms bin_rows
end
end RegularityTowerHeight
