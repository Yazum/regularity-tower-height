import Papers.RegularityTowerHeight.Sampling
import Papers.RegularityTowerHeight.CutTests
import Mathlib.Data.Fintype.Powerset

/- Simultaneous estimates on the upper triangle of a uniform refinement.
Only one sample is chosen, before any partition or cut. -/
namespace RegularityTowerHeight
open Finset Real
noncomputable section

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Test (n : ℕ) := Bool × Finset (Fin n) × Finset (Fin n)

theorem sampling_budget {n : ℕ} {ξ : ℝ} (hn : 1 ≤ (n : ℝ)) (hbig : 192 < ξ^2*n) :
    (Fintype.card (Test n) : ℝ) * exp (Fintype.card (Cell n) * (ξ / 8)^2) <
      exp (ξ / 8 * (ξ * (n : ℝ)^2 / 4)) := by
  have h2 : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  have hh : (2 : ℝ)^n ≤ exp (n : ℝ) := by
    simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) h2 n
  have hcard : (Fintype.card (Test n) : ℝ) ≤ exp (3*n) := by
    simp only [Test, Fintype.card_prod, Fintype.card_bool, Fintype.card_finset,
      Fintype.card_fin, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [show 3*(n:ℝ) = n+(n+n:ℝ) by ring,exp_add,exp_add]
    exact mul_le_mul (h2.trans (exp_le_exp.mpr hn))
      (mul_le_mul hh hh (by positivity) (exp_pos _).le) (by positivity) (exp_pos _).le
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcard (exp_pos _).le)
  rw [← exp_add, exp_lt_exp]
  simp only [Cell,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  linarith only [mul_lt_mul_of_pos_right hbig (by linarith : 0 < (n:ℝ))]

def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
def bit (b : Bool) : ℝ := if b then 1 else 0

variable {n : ℕ}

def upper (D : Table n) (i j : Fin n) (b : Bool) :=
  if i < j then D i j - bit b else 0

def fluct (D : Table n) (t : Test n) (e : Cell n) (b : Bool) :=
  if e.1 ∈ t.2.1 ∧ e.2 ∈ t.2.2 then
    (if t.1 then 1 else -1 : ℝ) * upper D e.1 e.2 b else 0

theorem fluct_centered (D : Table n) (t : Test n) (e : Cell n) :
    ∑ b, coin (D e.1 e.2) b * fluct D t e b = 0 := by
  rw [Fintype.sum_bool]
  simp only [coin,fluct,upper,bit, Bool.false_eq_true, if_false, if_true]
  split_ifs <;> ring

theorem fluct_bounded {D : Table n} (hd : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    (t : Test n) (e : Cell n) (b : Bool) : |fluct D t e b| ≤ 1 := by
  obtain ⟨h₀,h₁⟩ := hd e.1 e.2
  unfold fluct upper bit
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem fluct_sum (D : Table n) (a : Cell n → Bool) (u : Bool)
    (s t : Finset (Fin n)) :
    ∑ e : Cell n, fluct D (u,s,t) e (a e) =
      (if u then 1 else -1 : ℝ) * ∑ i ∈ s, ∑ j ∈ t, upper D i j (a (i,j)) := by
  change (∑ e : Cell n, if e.1 ∈ s ∧ e.2 ∈ t then
    (if u then 1 else -1 : ℝ) * upper D e.1 e.2 (a e) else 0) = _
  rw [← sum_filter, show univ.filter (fun e : Cell n => e.1 ∈ s ∧ e.2 ∈ t) = s ×ˢ t
    by ext; simp, ← mul_sum, sum_product]

theorem upper_choice {ξ : ℝ} (D : Table n) (hd : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    (hξ : 0 < ξ) (hsmall : ξ ≤ 1) (hn : 1 ≤ (n : ℝ)) (hbig : 192 < ξ^2*n) :
    ∃ a : Cell n → Bool, ∀ s t : Finset (Fin n),
      |∑ i ∈ s, ∑ j ∈ t, upper D i j (a (i,j))| < ξ * (n : ℝ)^2 / 4 := by
  have hw (e : Cell n) (b : Bool) : 0 ≤ coin (D e.1 e.2) b := by
    cases b
    · exact sub_nonneg.mpr (hd _ _).2
    · exact (hd _ _).1
  have hm (e : Cell n) : ∑ b, coin (D e.1 e.2) b = 1 := by
    rw [Fintype.sum_bool]
    change D e.1 e.2 + (1-D e.1 e.2) = 1
    ring
  obtain ⟨a,h⟩ := simultaneous_tests (fun e : Cell n => coin (D e.1 e.2)) (fluct D)
    hw hm (fluct_centered D) (fluct_bounded hd) (by positivity : 0 ≤ ξ/8)
    (by linarith) (sampling_budget hn hbig)
  refine ⟨a,fun s t => ?_⟩
  have h₁ := h (true,s,t)
  have h₂ := h (false,s,t)
  rw [fluct_sum,if_pos rfl,one_mul] at h₁
  rw [fluct_sum,if_neg Bool.false_ne_true,neg_one_mul] at h₂
  exact abs_lt.mpr ⟨by linarith only [h₂],h₁⟩

#print axioms upper_choice
end
end RegularityTowerHeight
