import Papers.RegularityTowerHeight.Shores

/- §78. A distinguished group of cells earns a quadratic energy gain.
The linear form of the gain can be integrated over the uncut coordinate. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores

def quad (m x : ℝ) := x * (x/m)

theorem restore {m x : ℝ} (h : 0 ≤ x ∧ x ≤ m) : m*(x/m) = x := by
  by_cases he : m = 0
  · have hx := le_antisymm (h.2.trans_eq he) h.1
    rw [hx,zero_div,mul_zero]
  exact mul_div_cancel₀ _ he

theorem quad_bounds {m x : ℝ} (h : 0 ≤ x ∧ x ≤ m) : 0 ≤ quad m x ∧ quad m x ≤ m :=
  ⟨mul_nonneg h.1 (div_nonneg h.1 (h.1.trans h.2)),
    (mul_le_of_le_one_right h.1 (div_le_one_of_le₀ h.2 (h.1.trans h.2))).trans h.2⟩

theorem tangent {m x : ℝ} (h : 0 ≤ x ∧ x ≤ m) (d : ℝ) :
    2*d*x - d^2*m ≤ quad m x := by
  unfold quad
  have he := restore h
  have ht := mul_nonneg (h.1.trans h.2) (sq_nonneg (x/m-d))
  linarith only [ht,congrArg (fun t => t*(x/m-2*d)) he]

variable {I : Type*} [Fintype I] {w f : I → ℝ} {m x : ℝ}

theorem tangent_sum (h : ∀ i, 0 ≤ f i ∧ f i ≤ w i) (hm : ∑ i, w i = m)
    (hx : ∑ i, f i = x) (d : ℝ) :
    2*d*x - d^2*m ≤ ∑ i, quad (w i) (f i) := by
  rw [← hm,← hx,mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun i _ => tangent (h i) d

theorem tangent_eq {m x : ℝ} (h : 0 ≤ x ∧ x ≤ m) :
    2*(x/m)*x - (x/m)^2*m = quad m x := by
  unfold quad
  linarith only [congrArg (fun t => t*(x/m)) (restore h)]

theorem quad_gain (h : ∀ i, 0 ≤ f i ∧ f i ≤ w i) (h0 : 0 ≤ x ∧ x ≤ m)
    (hm : ∑ i, w i = m) (hx : ∑ i, f i = x) (p : I → Prop) [DecidablePred p]
    {a b : ℝ} (ha : ∑ i : {i // p i}, w i.val = a)
    (hb : ∑ i : {i // p i}, f i.val = b) (c : ℝ) :
    quad m x + (2*c*(b - x/m*a) - c^2*a) ≤ ∑ i, quad (w i) (f i) := by
  let d := x/m
  have h₁ := tangent_sum (I := {i // p i}) (w := fun i => w i.val)
    (f := fun i => f i.val) (fun i => h _) ha hb (d+c)
  have he : (∑ i : {i // ¬p i}, w i.val) = m-a := by
    have ht := Fintype.sum_subtype_add_sum_subtype p w
    rw [hm,ha] at ht
    linarith
  have he' : (∑ i : {i // ¬p i}, f i.val) = x-b := by
    have ht := Fintype.sum_subtype_add_sum_subtype p f
    rw [hx,hb] at ht
    linarith
  have h₂ := tangent_sum (I := {i // ¬p i}) (w := fun i => w i.val)
    (f := fun i => f i.val) (fun i => h _) he he' d
  rw [← Fintype.sum_subtype_add_sum_subtype p (fun i => quad (w i) (f i))]
  unfold d at h₁ h₂
  linarith only [h₁,h₂,tangent_eq h0]

theorem quad_le_sum (h : ∀ i, 0 ≤ f i ∧ f i ≤ w i) (h0 : 0 ≤ x ∧ x ≤ m)
    (hm : ∑ i, w i = m) (hx : ∑ i, f i = x) :
    quad m x ≤ ∑ i, quad (w i) (f i) :=
  (tangent_eq h0).symm.trans_le (tangent_sum h hm hx _)

theorem gain_sq {m x d e : ℝ} (h : 0 ≤ x ∧ x ≤ m) (he : 0 ≤ e)
    (hd : e ≤ |x/m - d|) :
    e^2 * m ≤ 2*(x/m - d)*(x-d*m) - (x/m - d)^2*m := by
  have ha := pow_le_pow_left₀ he hd 2
  rw [sq_abs] at ha
  have hb := mul_le_mul_of_nonneg_right ha (h.1.trans h.2)
  linarith only [hb,congrArg (fun t => t * (x/m-d)) (restore h)]

end Shores

#print axioms Shores.quad_gain
#print axioms Shores.gain_sq
end
end RegularityTowerHeight
