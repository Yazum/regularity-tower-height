import Papers.RegularityTowerHeight.PairMean
import Papers.RegularityTowerHeight.TwoCopyTests
import Papers.RegularityTowerHeight.Refresh

/- v2 Lemma 3.1. One changed table cell can be read at either of the two coupled endpoints. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
    {μ : X × X → ℝ} {ν : Y × Y → ℝ}

abbrev Copies (X Y : Type*) := (X × X) × (Y × Y)
def pick (b : Bool) (x : X × X) := if b then x.2 else x.1
def endpoint (b : Bool) (z : Copies X Y) := (pick b z.1,pick b z.2)

theorem Subcoupling.probe (h : Subcoupling μ) (b : Bool) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    volume μ (fun z => f (pick b z)) ≤ volume (uniform X) f := by
  rw [volume,Fintype.sum_prod_type]
  cases b
  · exact sum_le_sum fun i _ => by
      simp only [pick,Bool.false_eq_true,if_false,← sum_mul]
      exact mul_le_mul_of_nonneg_right (h.row i) (hf i)
  rw [sum_comm]
  exact sum_le_sum fun j _ => by
    simp only [pick,if_true,← sum_mul]
    exact mul_le_mul_of_nonneg_right (h.col j) (hf j)

theorem probe_prod (hm : Subcoupling μ) (hn : Subcoupling ν)
    (b : Bool) (f : X × Y → ℝ) (hf : ∀ z, 0 ≤ f z) :
    volume (tensor μ ν) (fun z => f (endpoint b z)) ≤ volume (uniform (X × Y)) f := by
  rw [vol_product,uniform_prod]
  refine le_trans ?_ (hm.probe b (fun x => volume (uniform Y) (fun y => f (x,y)))
    (fun _ => sum_nonneg fun _ _ => mul_nonneg (uniform_nonneg _) (hf _)))
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (hn.probe b (fun y => f (pick b i,y)) (fun _ => hf _)) (hm.pos i)

def BalancedRead (read : X × Y → I) : Prop :=
  ∀ i, event (uniform (X × Y)) (fun z => read z = i) ≤ (Fintype.card I:ℝ)⁻¹

variable {read : X × Y → I}

theorem entry_change (hm : Subcoupling μ) (hn : Subcoupling ν)
    (h : BalancedRead read) (b : Choices) (C : Copies X Y → ℝ) (hc : Bounded C) :
    Influence (fun _ => 2/(Fintype.card I:ℝ)) (fun Z => volume (tensor μ ν)
      (fun z => C z * sampled b (read (endpoint false z)) (read (endpoint true z)) Z)) := by
  intro i A B hAB
  let U := fun t (z : Copies X Y) => flag (read (endpoint t z) = i)
  have hu (t) : volume (tensor μ ν) (U t) ≤ (Fintype.card I:ℝ)⁻¹ :=
    (probe_prod hm hn t (fun z => flag (read z = i)) (fun _ => (flag_bounds _).1)).trans (h i)
  have hz (z : Copies X Y) :
      C z * sampled b (read (endpoint false z)) (read (endpoint true z)) A -
      C z * sampled b (read (endpoint false z)) (read (endpoint true z)) B ≤
      U false z + U true z := by
    have hh : C z * sampled b (read (endpoint false z)) (read (endpoint true z)) A -
        C z * sampled b (read (endpoint false z)) (read (endpoint true z)) B ≤ 1 :=
      (sub_le_self _ (mul_nonneg (hc _).1 (sampled_range _ _ _ _).1)).trans
        ((mul_le_of_le_one_right (hc _).1 (sampled_range _ _ _ _).2).trans (hc _).2)
    unfold U
    by_cases h0 : read (endpoint false z) = i
    · refine hh.trans ?_
      simp only [flag,if_pos h0]
      split <;> norm_num
    by_cases h1 : read (endpoint true z) = i
    · refine hh.trans ?_
      simp only [flag,if_pos h1]
      split <;> norm_num
    simp [sampled,hAB _ h0,hAB _ h1,flag,h0,h1]
  rw [← vol_sub]
  refine le_trans (b := volume (tensor μ ν) (fun z => U false z + U true z))
    (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hz z) (mul_nonneg (hm.pos _) (hn.pos _))) ?_
  rw [vol_add,div_eq_mul_inv,two_mul]
  exact add_le_add (hu false) (hu true)
end V2

#print axioms V2.Subcoupling.probe
#print axioms V2.probe_prod
#print axioms V2.entry_change
end
end RegularityTowerHeight
