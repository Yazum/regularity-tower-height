import Papers.RegularityTowerHeight.FiniteEvents
import Papers.RegularityTowerHeight.LocalCertificate

/- §3.3. Conditional row averages, including the unnormalized identities at zero mass. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
  {E : X → Prop} {F : Y → Prop} {a ε c : ℝ}

def givenEvent (μ : X → ℝ) (E : X → Prop) (x : X) :=
  μ x * flag (E x) / event μ E

theorem given_law (h : Law μ) (he : 0 < event μ E) : Law (givenEvent μ E) := by
  refine ⟨fun x => div_nonneg (mul_nonneg (h.pos _) (flag_bounds _).1) he.le,?_⟩
  unfold givenEvent
  rw [← sum_div]
  exact div_self he.ne'

theorem given_support {x : X} (h : givenEvent μ E x ≠ 0) : E x := by
  by_contra hx
  simp [givenEvent,flag,hx] at h

theorem given_mul (h : Law μ) (E : X → Prop) (x : X) :
    event μ E * givenEvent μ E x = μ x * flag (E x) := by
  by_cases he : event μ E = 0
  · rw [he,zero_mul]
    exact (zero_volume h.pos (f := fun y => flag (E y)) (fun _ => flag_bounds _) he x).symm
  exact mul_div_cancel₀ _ he

def rowMean (μ : X → ℝ) (W : X × Y → ℝ) (E : X → Prop) (y : Y) :=
  volume (givenEvent μ E) (fun x => W (x,y))

theorem vol_sub (μ : X → ℝ) (f g : X → ℝ) :
    volume μ (fun x => f x - g x) = volume μ f - volume μ g := by
  simp only [volume,mul_sub,sum_sub_distrib]

theorem row_integral (h : Law μ) (ν : Y → ℝ) (W : X × Y → ℝ)
    (E : X → Prop) (F : Y → Prop) :
    integral₂ μ ν W (fun x => flag (E x)) (fun y => flag (F y)) =
      event μ E * volume ν (fun y => flag (F y) * rowMean μ W E y) := by
  simp only [integral₂,dot,tensor,Fintype.sum_prod_type,rowMean,volume,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  calc
    _ = μ x * flag (E x) * (ν y * W (x,y) * flag (F y)) := by ring
    _ = _ := by rw [← given_mul h E x];ring

theorem restricted_mean (h : Law μ) (h' : Law ν) (W : X × Y → ℝ)
    (E : X → Prop) (F : Y → Prop) :
    integral₂ μ ν W (fun x => flag (E x)) (fun y => flag (F y)) =
      (event μ E * event ν F) * volume (givenEvent ν F) (rowMean μ W E) := by
  rw [row_integral h,mul_assoc]
  refine congrArg _ ?_
  unfold volume
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by rw [← mul_assoc (event ν F),given_mul h',mul_assoc]

#print axioms given_law
#print axioms given_mul
#print axioms restricted_mean
end
end RegularityTowerHeight
