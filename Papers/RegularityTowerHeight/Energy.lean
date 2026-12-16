import Papers.RegularityTowerHeight.Cells
import Papers.RegularityTowerHeight.Gram
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Sqrt

/- U3. Energies of nested conditional averages. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def uniform (X : Type*) [Fintype X] (_ : X) := (Fintype.card X : ℝ)⁻¹

omit [DecidableEq X] in
theorem uniform_nonneg (x : X) : 0 ≤ uniform X x := inv_nonneg.mpr (Nat.cast_nonneg _)

omit [DecidableEq X] in
theorem uniform_sum [Nonempty X] : ∑ x, uniform X x = 1 := by
  have hc : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold uniform
  rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hc.ne']

def pair (f g : X → ℝ) := dot (uniform X) f g
def squareAvg (f : X → ℝ) := pair f f
def index (P : Cells X) (f : X → ℝ) := squareAvg (project P f)

omit [DecidableEq X] in
theorem squareAvg_nonneg (f : X → ℝ) : 0 ≤ squareAvg f :=
  dot_self_nonneg uniform_nonneg f

omit [DecidableEq X] in
theorem squareAvg_le [Nonempty X] {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) : squareAvg f ≤ 1 := by
  refine le_trans (sum_le_sum fun x _ => ?_) (uniform_sum (X := X)).le
  refine mul_le_of_le_one_right (uniform_nonneg x) ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
  rwa [sq_abs,sq,one_pow] at h

omit [DecidableEq X] in
theorem pair_sub (f g h : X → ℝ) :
    pair (fun x => f x - g x) h = pair f h - pair g h := by
  simp only [pair,dot,sub_mul,mul_sub,sum_sub_distrib]

omit [DecidableEq X] in
theorem squareAvg_sub (f g : X → ℝ) :
    squareAvg (fun x => f x - g x) = squareAvg f + squareAvg g - 2 * pair f g := by
  unfold squareAvg pair dot
  rw [← sum_add_distrib,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem pair_project (P : Cells X) (f g : X → ℝ) (hg : constantOn P g) :
    pair (project P f) g = pair f g := by
  unfold pair dot uniform
  rw [← mul_sum,← mul_sum,project_test P f g hg]

theorem index_diff {P Q : Cells X} (h : Finer Q P) (f : X → ℝ) :
    squareAvg (fun x => project Q f x - project P f x) = index Q f - index P f := by
  rw [squareAvg_sub,pair_project Q f _ ((project_const P f).finer h),
    ← pair_project P f _ (project_const P f)]
  unfold index squareAvg
  ring

theorem index_mono {P Q : Cells X} (h : Finer Q P) (f : X → ℝ) :
    index P f ≤ index Q f :=
  sub_nonneg.mp ((index_diff h f) ▸
    squareAvg_nonneg (fun x => project Q f x - project P f x))

theorem index_le (P : Cells X) (f : X → ℝ) : index P f ≤ squareAvg f := by
  have h := squareAvg_nonneg (fun x => f x - project P f x)
  rw [squareAvg_sub,← pair_project P f _ (project_const P f)] at h
  unfold index squareAvg at *
  linarith

theorem index_gain [Nonempty X] {P Q : Cells X} (h : Finer Q P)
    (f g : X → ℝ) (hg : constantOn Q g) (hb : ∀ x, |g x| ≤ 1) :
    pair (fun x => f x - project P f x) g ^ 2 ≤ index Q f - index P f := by
  rw [pair_sub,← pair_project Q f g hg,← pair_sub,← index_diff h]
  exact (dot_cauchy uniform_nonneg _ _).trans
    (mul_le_of_le_one_right (squareAvg_nonneg _) (squareAvg_le hb))

omit [Fintype X] [DecidableEq X] in
theorem average_bounds (s : Finset X) (hs : s.Nonempty) (f : X → ℝ) {a b : ℝ}
    (h : ∀ x ∈ s, a ≤ f x ∧ f x ≤ b) : a ≤ average s f ∧ average s f ≤ b := by
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  unfold average
  rw [le_div_iff₀ hn,div_le_iff₀ hn,mul_comm a,mul_comm b]
  constructor
  · simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := s) fun x hx => (h x hx).1
  · simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := s) fun x hx => (h x hx).2

theorem project_bounds (P : Cells X) (f : X → ℝ) {a b : ℝ} (hf : ∀ x, a ≤ f x ∧ f x ≤ b)
    (x : X) : a ≤ project P f x ∧ project P f x ≤ b :=
  average_bounds _ ⟨x, P.mem_part (mem_univ x)⟩ _ (fun y _ => hf y)

#print axioms index_diff
#print axioms index_gain
end
end RegularityTowerHeight
