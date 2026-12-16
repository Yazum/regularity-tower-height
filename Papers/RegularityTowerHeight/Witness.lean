import Papers.RegularityTowerHeight.Energy
import Mathlib.Data.Fintype.Pi

/- U3. Each old rectangle may choose its own two sets and sign.
In the column-only increment the new code has one bit per old row class. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def points (X : Type*) [Fintype X] [DecidableEq X] : Cells X := splitBy id

theorem points_eq (x y : X) : (points X).part x = (points X).part y ↔ x = y :=
  split_eq id x y

theorem points_finer (P : Cells X) : Finer (points X) P :=
  fun x y h => congrArg P.part ((points_eq x y).mp h)

def step (P Q : Cells X) (W : X × X → ℝ) := project (blocks P Q) W
def column (Q : Cells X) (W : X × X → ℝ) := step (points X) Q W

structure Witness (P Q : Cells X) where
  row : P.parts → Q.parts → X → Bool
  col : P.parts → Q.parts → X → Bool
  sign : P.parts → Q.parts → ℝ
  bound : ∀ i j, |sign i j| ≤ 1

variable {P Q R : Cells X}

def Witness.read (w : Witness P Q) (z : X × X) :=
  let i := label P z.1
  let j := label Q z.2
  if w.row i j z.1 && w.col i j z.2 then w.sign i j else 0

theorem Witness.read_bound (w : Witness P Q) (z : X × X) : |w.read z| ≤ 1 := by
  simp only [Witness.read]
  split
  · exact w.bound _ _
  · simp

def LocalCut (P Q : Cells X) (D : X × X → ℝ) (ξ : ℝ) :=
  ∀ w : Witness P Q, pair D w.read ≤ ξ

def Witness.rowCol (w : Witness P P) (x : X) (p : P.parts × P.parts) :=
  (w.row p.1 p.2 x, w.col p.1 p.2 x)

def Witness.lastColumn (w : Witness P Q) (x : X) (i : P.parts) :=
  w.col i (label Q x) x

theorem Witness.refine_both (w : Witness P P) (h : Finer Q P) :
    ∃ R : Cells X, Finer R Q ∧ R.parts.card ≤ Q.parts.card * 4^(P.parts.card^2) ∧
      constantOn (blocks R R) w.read := by
  refine ⟨refineBy Q w.rowCol,refine_finer _ _,(refine_size _ _).trans_eq ?_,?_⟩
  · simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,sq]
  intro z z' hz
  obtain ⟨hx,hy⟩ := (blocks_eq _ _ _ _).mp hz
  obtain ⟨hx,hc⟩ := (refine_eq Q w.rowCol _ _).mp hx
  obtain ⟨hy,hd⟩ := (refine_eq Q w.rowCol _ _).mp hy
  have hrow := congrArg Prod.fst (congrFun hc (label P z'.1,label P z'.2))
  have hcol := congrArg Prod.snd (congrFun hd (label P z'.1,label P z'.2))
  simp only [rowCol] at hrow hcol
  simp only [read,same_label.mpr (h hx),same_label.mpr (h hy),hrow,hcol]

theorem Witness.refine_column (w : Witness P Q) :
    ∃ R : Cells X, Finer R Q ∧ R.parts.card ≤ Q.parts.card * 2^P.parts.card ∧
      constantOn (blocks (points X) R) w.read := by
  refine ⟨refineBy Q w.lastColumn,refine_finer _ _,(refine_size _ _).trans_eq ?_,?_⟩
  · simp only [Fintype.card_fun,Fintype.card_coe,Fintype.card_bool]
  intro z z' hz
  obtain ⟨hx,hy⟩ := (blocks_eq _ _ _ _).mp hz
  obtain ⟨hy,hcode⟩ := (refine_eq Q w.lastColumn _ _).mp hy
  have hcol := congrFun hcode (label P z'.1)
  simp only [lastColumn,same_label.mpr hy] at hcol
  simp only [read,(points_eq _ _).mp hx,same_label.mpr hy,hcol]

def potential (Q : Cells X) (W : X × X → ℝ) :=
  index (blocks Q Q) W + index (blocks (points X) Q) W

theorem potential_nonneg (Q : Cells X) (W : X × X → ℝ) : 0 ≤ potential Q W :=
  add_nonneg (squareAvg_nonneg _) (squareAvg_nonneg _)

theorem potential_le [Nonempty X] (Q : Cells X) (W : X × X → ℝ) (hw : ∀ z, |W z| ≤ 1) :
    potential Q W ≤ 2 :=
  (add_le_add ((index_le _ _).trans (squareAvg_le hw))
    ((index_le _ _).trans (squareAvg_le hw))).trans (by norm_num)

variable [Nonempty X] {ξ : ℝ} {W : X × X → ℝ}

theorem improve_both (h : Finer Q P) (hx : 0 < ξ)
    (hfail : ¬ LocalCut P P (fun z => W z - step Q Q W z) ξ) :
    ∃ R : Cells X, Finer R Q ∧ R.parts.card ≤ Q.parts.card * 4^(P.parts.card^2) ∧
      potential Q W + ξ^2 < potential R W := by
  unfold LocalCut at hfail
  obtain ⟨w,hw⟩ := not_forall.mp hfail
  replace hw := lt_of_not_ge hw
  obtain ⟨R,hr,hsize,hread⟩ := w.refine_both h
  refine ⟨R,hr,hsize,?_⟩
  have hg := index_gain (hr.blocks hr) W w.read hread w.read_bound
  have hmono := index_mono ((Finer.refl (points X)).blocks hr) W
  have hsq := pow_lt_pow_left₀ hw hx.le (by decide : (2:ℕ) ≠ 0)
  unfold potential
  unfold step at hsq
  linarith only [hg,hmono,hsq]

theorem improve_column (hx : 0 < ξ)
    (hfail : ¬ LocalCut P Q (fun z => W z - column Q W z) ξ) :
    ∃ R : Cells X, Finer R Q ∧ R.parts.card ≤ Q.parts.card * 2^P.parts.card ∧
      potential Q W + ξ^2 < potential R W := by
  unfold LocalCut at hfail
  obtain ⟨w,hw⟩ := not_forall.mp hfail
  replace hw := lt_of_not_ge hw
  obtain ⟨R,hr,hsize,hread⟩ := w.refine_column
  refine ⟨R,hr,hsize,?_⟩
  have hg := index_gain ((Finer.refl (points X)).blocks hr) W w.read hread w.read_bound
  have hmono := index_mono (hr.blocks hr) W
  have hsq := pow_lt_pow_left₀ hw hx.le (by decide : (2:ℕ) ≠ 0)
  unfold potential
  unfold column step at hsq
  linarith only [hg,hmono,hsq]

#print axioms improve_both
#print axioms improve_column
end
end RegularityTowerHeight
