import Papers.RegularityTowerHeight.Conditional

/- Finite Doob L² for U4. At each step charge only the increase of
the running maximum, a nonnegative function of the current cell. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem signed_projection (P : Cells X) (F g : X → ℝ)
    (hg : constantOn P g) (hg₀ : ∀ x, 0 ≤ g x) :
    pair (fun x => |project P F x|) g ≤ pair (fun x => |F x|) g := by
  let t := fun x => if 0 ≤ project P F x then g x else -g x
  have ht : constantOn P t := by
    intro x y h
    simp only [t,project_const P F h,hg h]
  have hsg : pair (fun x => |project P F x|) g = pair (project P F) t := by
    refine sum_congr rfl fun x _ => ?_
    dsimp only [t]
    split
    · rw [abs_of_nonneg ‹_›]
    · rw [abs_of_neg (not_le.mp ‹_›)]
      ring
  rw [hsg,pair_project P F t ht]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (uniform_nonneg x)
  unfold t
  split
  · exact mul_le_mul_of_nonneg_right (le_abs_self _) (hg₀ x)
  · rw [mul_neg,← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le_abs _) (hg₀ x)

theorem running_step (P : Cells X) (F M : X → ℝ) (hc : constantOn P M)
    (hM : squareAvg M ≤ 2 * pair (fun x => |F x|) M) :
    let N := fun x => max (M x) |project P F x|
    squareAvg N ≤ 2 * pair (fun x => |F x|) N := by
  intro N
  let d := fun x => N x - M x
  have hd : constantOn P d := by
    intro x y h
    simp only [d,N,hc h,project_const P F h]
  have hh := signed_projection P F d hd (fun x => sub_nonneg.mpr (le_max_left _ _))
  have hincr : squareAvg N ≤ squareAvg M + 2 * pair (fun x => |project P F x|) d := by
    unfold squareAvg pair dot
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have hs : N x * N x ≤ M x * M x + 2 * (|project P F x| * d x) := by
      unfold d N
      rcases le_total (M x) |project P F x| with h | h
      · rw [max_eq_right h]
        linarith only [sq_nonneg (M x - |project P F x|)]
      · rw [max_eq_left h]
        simp
    linarith only [mul_le_mul_of_nonneg_left hs (uniform_nonneg x)]
  have he : pair (fun x => |F x|) d =
      pair (fun x => |F x|) N - pair (fun x => |F x|) M := by
    simp only [pair,dot,d,mul_sub,sum_sub_distrib]
  linarith only [hincr,hM,hh,he]

theorem running_max (P : ℕ → Cells X) (hP : ∀ i, Finer (P (i+1)) (P i))
    (F : X → ℝ) (n : ℕ) :
    ∃ M : X → ℝ, constantOn (P n) M ∧ (∀ x, 0 ≤ M x) ∧
      (∀ i < n, ∀ x, |project (P i) F x| ≤ M x) ∧
      squareAvg M ≤ 2 * pair (fun x => |F x|) M := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0,fun _ _ _ => rfl,fun _ => le_rfl,
      fun i hi => (Nat.not_lt_zero i hi).elim, by simp [squareAvg,pair,dot]⟩
  | succ n ih =>
    obtain ⟨M,hc,h₀,hmax,hm⟩ := ih
    refine ⟨fun x => max (M x) |project (P n) F x|,?_,fun x => (h₀ x).trans (le_max_left _ _),
      ?_,running_step _ _ _ hc hm⟩
    · apply constantOn.finer _ (hP n)
      intro x y h
      simp only [hc h,project_const (P n) F h]
    · intro i hi x
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact (hmax _ h x).trans (le_max_left _ _)
      · exact le_max_right _ _

theorem finite_doob (P : ℕ → Cells X) (hP : ∀ i, Finer (P (i+1)) (P i))
    (F : X → ℝ) (n : ℕ) :
    ∃ M : X → ℝ, (∀ x, 0 ≤ M x) ∧ (∀ i < n, ∀ x, |project (P i) F x| ≤ M x) ∧
      squareAvg M ≤ 4 * squareAvg F := by
  obtain ⟨M,_,h₀,hmax,hm⟩ := running_max P hP F n
  refine ⟨M,h₀,hmax,?_⟩
  have hc : pair (fun x => |F x|) M ^ 2 ≤ squareAvg F * squareAvg M := by
    have he : squareAvg (fun x => |F x|) = squareAvg F :=
      sum_congr rfl fun x _ => by rw [← sq,sq_abs,sq]
    rw [← he]
    exact dot_cauchy uniform_nonneg _ _
  rcases (squareAvg_nonneg M).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg (by norm_num) (squareAvg_nonneg _)
  · apply le_of_mul_le_mul_right _ hz
    linarith only [pow_le_pow_left₀ hz.le hm 2,hc]

#print axioms finite_doob
end
end RegularityTowerHeight
