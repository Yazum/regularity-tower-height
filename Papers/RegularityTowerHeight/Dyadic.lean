import Papers.RegularityTowerHeight.Gram
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/- U1. Bounds on a dyadic family. We use the geometric majorant
(3/4)^h for 2^(-h/2), allowing a constant independent of both grid lengths. -/
namespace RegularityTowerHeight
open Finset
noncomputable section

def decay (i j : ℕ) : ℝ := (3/4 : ℝ)^((i-j)+(j-i))
def cap (a : ℝ) (i : ℕ) := a * (1/2 : ℝ)^i

theorem cap_pos {a : ℝ} (ha : 0 < a) (i : ℕ) : 0 < cap a i := by
  unfold cap
  positivity

theorem decay_pos (i j : ℕ) : 0 < decay i j := by unfold decay; positivity

theorem geom_bound (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) {B : ℝ} (hB : 1 ≤ B*(1-r)) (n : ℕ) :
    ∑ i ∈ range n, r^i ≤ B := by
  have h : (∑ i ∈ range n, r^i) * (1-r) = 1 - r^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, add_mul, ih, pow_succ]; ring
  have hpos : 0 < 1-r := sub_pos.mpr hr'
  exact le_of_mul_le_mul_right ((h.le.trans (sub_le_self _ (pow_nonneg hr _))).trans hB) hpos

theorem decay_sum_any (n i : ℕ) : ∑ j : Fin n, decay i j ≤ 8 := by
  let d := fun j : Fin n => (i-j.val)+(j.val-i)
  have bound (s : Finset (Fin n)) (hinj : Set.InjOn d ↑s) : ∑ j ∈ s, decay i j ≤ 4 := by
    have hs : s.image d ⊆ range (n+i) := by
      intro k hk
      obtain ⟨j,_,rfl⟩ := mem_image.mp hk
      rw [mem_range]
      unfold d
      omega
    calc
      _ = ∑ k ∈ s.image d, (3/4:ℝ)^k := (sum_image hinj).symm
      _ ≤ ∑ k ∈ range (n+i), (3/4:ℝ)^k :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
      _ ≤ 4 := geom_bound _ (by norm_num) (by norm_num) (by norm_num) (n+i)
  rw [← sum_filter_add_sum_filter_not _ (fun j : Fin n => j.val ≤ i)]
  have h₁ := bound (univ.filter fun j => j.val ≤ i) (by
    intro a ha b hb he
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    unfold d at he
    omega)
  have h₂ := bound (univ.filter fun j => ¬j.val ≤ i) (by
    intro a ha b hb he
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    unfold d at he
    omega)
  linarith only [h₁,h₂]

theorem decay_sum {n : ℕ} (i : Fin n) : ∑ j : Fin n, decay i j ≤ 8 :=
  decay_sum_any n i

theorem decay_cap {a : ℝ} (ha : 0 < a) {i j : ℕ} (hij : i ≤ j) :
    cap a j ≤ decay i j * (Real.sqrt (cap a i) * Real.sqrt (cap a j)) := by
  have hi := cap_pos ha i
  have hj := cap_pos ha j
  have hh : cap a j ≤ (decay i j)^2 * cap a i := by
    have hprod : cap a j = (1/2:ℝ)^(j-i) * cap a i := by
      unfold cap
      rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hij]
    rw [hprod,decay,Nat.sub_eq_zero_of_le hij,zero_add,pow_right_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hi.le
  apply le_of_sq_le_sq _ (mul_nonneg (decay_pos _ _).le (by positivity))
  rw [mul_pow,mul_pow,Real.sq_sqrt hi.le,Real.sq_sqrt hj.le,← mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right hh hj.le

variable {Ω : Type*} [Fintype Ω]

def TestAt (w f : Ω → ℝ) (a : ℝ) : Prop :=
  (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∑ x, w x * f x) ≤ a

def unitTest (f : Ω → ℝ) (a : ℝ) (x : Ω) := f x / Real.sqrt a

theorem dot_unit {w f g : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) {a : ℝ} (ha : 0 < a)
    {i j : ℕ} (hf : TestAt w f (cap a i)) (hg : TestAt w g (cap a j)) :
    |dot w (unitTest f (cap a i)) (unitTest g (cap a j))| ≤ decay i j := by
  have hi := cap_pos ha i
  have hj := cap_pos ha j
  have hs : 0 ≤ dot w f g :=
    sum_nonneg fun x _ => mul_nonneg (hw x) (mul_nonneg (hf.1 x).1 (hg.1 x).1)
  have hle : dot w f g ≤ cap a j :=
    le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (hg.1 x).1 (hf.1 x).2) (hw x)) hg.2
  have hle' : dot w f g ≤ cap a i :=
    le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (hf.1 x).1 (hg.1 x).2) (hw x)) hf.2
  have hd : dot w (unitTest f (cap a i)) (unitTest g (cap a j)) =
      dot w f g / (Real.sqrt (cap a i) * Real.sqrt (cap a j)) := by
    unfold dot unitTest
    rw [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun x _ => by simp only [div_eq_mul_inv]; ring
  rw [hd,abs_of_nonneg (div_nonneg hs (by positivity)),div_le_iff₀ (by positivity)]
  rcases le_total i j with h | h
  · exact hle.trans (decay_cap ha h)
  · rw [show decay i j = decay j i by unfold decay; rw [add_comm],mul_comm (Real.sqrt _)]
    exact hle'.trans (decay_cap ha h)

#print axioms decay_sum
#print axioms dot_unit
end
end RegularityTowerHeight
