import Papers.RegularityTowerHeight.Dyadic
import Mathlib.Data.Fintype.Prod

/- U1, lines 11–15. There is no need for a common optimizer in a row or column. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

def tensor (f : X → ℝ) (g : Y → ℝ) (z : X × Y) := f z.1 * g z.2

theorem tensor_dot (μ : X → ℝ) (ν : Y → ℝ) (f f' : X → ℝ) (g g' : Y → ℝ) :
    dot (tensor μ ν) (tensor f g) (tensor f' g') = dot μ f f' * dot ν g g' := by
  unfold dot
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by unfold tensor; ring

def normalized (f : X → ℝ) (g : Y → ℝ) (a b : ℝ) :=
  tensor (unitTest f a) (unitTest g b)

/-- Signed integral. Weight functions are included in the measure factors. -/
def integral₂ (μ : X → ℝ) (ν : Y → ℝ) (D : X × Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :=
  dot (tensor μ ν) D (tensor f g)

theorem tensor_readout (μ : X → ℝ) (ν : Y → ℝ) (D : X × Y → ℝ) (f : X → ℝ)
    (g : Y → ℝ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    dot (tensor μ ν) D (normalized f g a b) = integral₂ μ ν D f g / Real.sqrt (a*b) := by
  unfold integral₂ dot normalized
  rw [Real.sqrt_mul ha, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  simp only [tensor,unitTest,div_eq_mul_inv]
  ring

abbrev Grid (m n : ℕ) := Fin m × Fin n

theorem grid_decay {m n : ℕ} (p : Grid m n) :
    ∑ q : Grid m n, decay p.1 q.1 * decay p.2 q.2 ≤ 64 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum, ← sum_mul]
  exact (mul_le_mul (decay_sum p.1) (decay_sum p.2)
    (sum_nonneg fun _ _ => (decay_pos _ _).le) (by norm_num)).trans (by norm_num)

theorem grid_gram {m n : ℕ} {μ : X → ℝ} {ν : Y → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hν : ∀ y, 0 ≤ ν y) (D : X × Y → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : Grid m n → X → ℝ) (g : Grid m n → Y → ℝ)
    (hf : ∀ p, TestAt μ (f p) (cap a p.1)) (hg : ∀ p, TestAt ν (g p) (cap b p.2)) :
    ∑ p : Grid m n, (integral₂ μ ν D (f p) (g p) /
      Real.sqrt (cap a p.1 * cap b p.2))^2 ≤ 64 * dot (tensor μ ν) D D := by
  let v := fun p : Grid m n => normalized (f p) (g p) (cap a p.1) (cap b p.2)
  have hr (p : Grid m n) : ∑ q, |dot (tensor μ ν) (v p) (v q)| ≤ 64 := by
    refine le_trans (sum_le_sum fun q _ => ?_) (grid_decay p)
    unfold v normalized
    rw [tensor_dot, abs_mul]
    exact mul_le_mul (dot_unit hμ ha (hf p) (hf q)) (dot_unit hν hb (hg p) (hg q))
      (abs_nonneg _) (decay_pos _ _).le
  have hw (z : X × Y) : 0 ≤ tensor μ ν z := mul_nonneg (hμ _) (hν _)
  refine le_trans (le_of_eq (sum_congr rfl fun p _ => ?_))
    (gram_analysis hw v D (by norm_num) hr)
  exact congrArg (fun x : ℝ => x^2) (tensor_readout μ ν D (f p) (g p) (cap_pos ha _).le _).symm

#print axioms grid_gram
end
end RegularityTowerHeight
