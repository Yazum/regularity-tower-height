import Papers.RegularityTowerHeight.ShortLists

/- v2 §3.4. Selected masses use whole-class units. The global normalization is by body mass. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X J : Type*} [Fintype X] [Fintype J] {s : ℕ} {μ : X → ℝ}
    {P : SitePrediction μ (Fin s)}

structure Selection {X : Type*} [Fintype X] {μ : X → ℝ} {s : ℕ}
    (P : SitePrediction μ (Fin s)) where
  test : P.part.Label → X → ℝ
  range : ∀ i, Bounded (test i)
  support : ∀ i x, test i x ≠ 0 → P.core i x

namespace Selection
variable (A : Selection P)

def atom (i : P.part.Label) (x : X) := P.part.post i x * A.test i x
def mass (i : P.part.Label) := ∑ x, A.atom i x
def weight (P : SitePrediction μ (Fin s)) (i : P.part.Label) := (3/2)*P.part.weight i
def selected (z : P.part.Label × X) := weight P z.1 * A.atom z.1 z.2
def total := ∑ z, A.selected z

theorem atom_pos (i x) : 0 ≤ A.atom i x :=
  mul_nonneg ((P.part.conditional i).pos x) (A.range i x).1

theorem atom_support {i x} (h : A.atom i x ≠ 0) : P.core i x :=
  A.support i x (right_ne_zero_of_mul h)

theorem atom_slice (i x) : A.atom i x ≤ P.part.post i x * flag (P.slice i x) := by
  by_cases h : A.test i x = 0
  · rw [atom,h,mul_zero]
    exact mul_nonneg ((P.part.conditional i).pos _) (flag_bounds _).1
  apply mul_le_mul_of_nonneg_left _ ((P.part.conditional i).pos _)
  simpa only [flag,if_pos (A.support i x h).2] using (A.range i x).2

theorem mass_slice (i) : A.mass i ≤ event (P.part.post i) (P.slice i) :=
  sum_le_sum fun _ _ => A.atom_slice _ _

theorem mass_range (i) : 0 ≤ A.mass i ∧ A.mass i ≤ 1 :=
  ⟨sum_nonneg fun x _ => A.atom_pos i x,
    (A.mass_slice i).trans ((P.part.conditional i).event_bounds _).2⟩

theorem weight_pos (P : SitePrediction μ (Fin s)) (i) : 0 ≤ weight P i :=
  mul_nonneg (by norm_num) (P.part.prior.pos _)

theorem selected_pos (z) : 0 ≤ A.selected z :=
  mul_nonneg (weight_pos _ _) (A.atom_pos _ _)

theorem selected_support {i x} (h : A.selected (i,x) ≠ 0) : P.core i x :=
  A.atom_support (right_ne_zero_of_mul h)

theorem integrate (f : P.part.Label × X → ℝ) :
    volume A.selected f = volume (weight P)
      (fun i => volume (A.atom i) (fun x => f (i,x))) := by
  simp only [volume,selected,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem sum_mass : A.total = volume (weight P) A.mass := by
  simp only [total,selected,Fintype.sum_prod_type,mass,volume,← mul_sum]

def atGuess (P : SitePrediction μ (Fin s)) (z : P.part.Label × X) := P.guess z.1

theorem cap (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    volume A.selected (fun z => f z.2) ≤
      3/2*volume μ (fun x => flag (P.body x)*f x) := by
  rw [A.integrate,← P.part.average,← vol_smul]
  refine sum_le_sum fun i _ => ?_
  simp only [weight,volume,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hx := (A.atom_slice i x).trans (mul_le_mul_of_nonneg_left
    (flag_le (show P.slice i x → P.body x from fun hx => hx.1)) ((P.part.conditional i).pos _))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (hf x))
    (weight_pos P i)).trans_eq (by unfold weight;ring)

end Selection
end V2

#print axioms V2.Selection.mass_range
#print axioms V2.Selection.selected_support
#print axioms V2.Selection.integrate
#print axioms V2.Selection.cap
end
end RegularityTowerHeight
