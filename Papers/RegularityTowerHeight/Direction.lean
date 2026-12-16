import Papers.RegularityTowerHeight.Posterior

/- U4. One direction of the off-diagonal main term. A single envelope
works for every tested subset, including those chosen after both reports. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X : Type*} [Fintype X] {μ f : X → ℝ}

theorem budget_cauchy (h : Law μ) (hf : Bounded f) (F : X → ℝ) :
    dot μ F f ^ 2 ≤ dot μ F F * volume μ f := by
  have hle : dot μ f f ≤ volume μ f :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (hf x).1 (hf x).2) (h.pos x)
  exact (dot_cauchy h.pos F f).trans
    (mul_le_mul_of_nonneg_left hle (dot_self_nonneg h.pos _))

theorem unif_pair (f : X × X → ℝ) :
    volume (uniform (X × X)) f =
      volume (uniform X) (fun y => volume (uniform X) (fun x => f (x,y))) := by
  rw [show uniform (X × X) = tensor (uniform X) (uniform X) from funext uniform_product,
    vol_product,vol_comm]

variable [DecidableEq X] {L : ℕ} (C : ℕ → Cells X) {d : Fin L → ℝ} (M : X × X → ℝ)

def mainCost (C : ℕ → Cells X) (M : X × X → ℝ) (δ : ℝ)
    (d : Fin L → ℝ) (z : X × X) :=
  δ^3 * dot (posterior C d z.1) (fun x => M (x,z.2)) (fun x => M (x,z.2))

theorem main_mean (hd : Law d) (δ : ℝ) :
    volume (uniform (X × X)) (mainCost C M δ d) = δ^3 * squareAvg M := by
  unfold mainCost
  rw [vol_smul,unif_pair]
  change _ = δ^3 * volume (uniform (X × X)) (fun z => M z * M z)
  rw [unif_pair]
  congr 1
  apply congrArg (volume (uniform X))
  funext y
  unfold dot
  rw [vol_sum _ (fun x t => posterior C d t x * (M (x,y) * M (x,y)))]
  refine sum_congr rfl fun x _ => ?_
  rw [show (fun t => posterior C d t x * (M (x,y) * M (x,y))) =
    fun t => (M (x,y) * M (x,y)) * posterior C d t x by funext;ring,
    vol_smul _ (fun t => posterior C d t x),posterior_marginal C hd,mul_comm]

theorem main_sq (hd : Law d) (z : X × X) (hf : Bounded f) {δ : ℝ}
    (hm : volume (posterior C d z.1) f = δ) :
    (dot (posterior C d z.1) (fun x => M (x,z.2)) f * δ)^2 ≤ mainCost C M δ d z := by
  rw [mul_pow,mainCost]
  refine (mul_le_mul_of_nonneg_right
    (budget_cauchy (posterior_law C hd z.1) hf _) (sq_nonneg δ)).trans_eq ?_
  rw [hm]; ring

omit [DecidableEq X] in
theorem dot_blend (d : Fin L → ℝ) (μ : Fin L → X → ℝ) (F f : X → ℝ) :
    (∑ i, d i * dot (μ i) F f) = dot (blend d μ) F f :=
  (vol_blend d μ (fun x => F x * f x)).symm

theorem main_sum {e : Fin L → ℝ} (z : X × X) {f g : X → ℝ} {δ : ℝ}
    (hm : volume (posterior C e z.2) g = δ) :
    (∑ i : Fin L, ∑ j : Fin L, d i * e j * (dot (cond (C i) z.1) (fun x => M (x,z.2)) f *
      volume (cond (C j) z.2) g)) =
      dot (posterior C d z.1) (fun x => M (x,z.2)) f * δ := by
  rw [← hm,posterior,posterior,← dot_blend,vol_blend,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by unfold ancestors;ring

#print axioms main_mean
#print axioms main_sq
#print axioms main_sum
end
end RegularityTowerHeight
