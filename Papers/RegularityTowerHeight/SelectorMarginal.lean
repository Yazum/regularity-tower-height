import Papers.RegularityTowerHeight.SiteMarginals

/- v2 §3.4. Forget the selected class without assuming the selector is independent of the signs. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] {s : ℕ} {μ : X → ℝ} {P : SitePrediction μ (Fin s)}

def bodyLaw (P : SitePrediction μ (Fin s)) (x : X) := 3/2 * (μ x * flag (P.body x))

theorem body_law (h : event μ P.body = 2/3) : Law (bodyLaw P) := by
  refine ⟨fun x => mul_nonneg (by norm_num) (mul_nonneg (P.part.base.pos x)
    (flag_bounds _).1),?_⟩
  unfold bodyLaw
  rw [← mul_sum]
  change 3/2 * event μ P.body = 1
  rw [h]
  norm_num

namespace Selection
variable (A : Selection P)

def marginal (x : X) := ∑ i, A.selected (i,x)

theorem marginal_range (x : X) : 0 ≤ A.marginal x ∧ A.marginal x ≤ bodyLaw P x := by
  refine ⟨sum_nonneg fun _ _ => A.selected_pos _,?_⟩
  unfold bodyLaw
  rw [← P.part.marginal x,volume,sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := (A.atom_slice i x).trans (mul_le_mul_of_nonneg_left
    (flag_le (show P.slice i x → P.body x from fun h => h.1)) ((P.part.conditional i).pos x))
  refine (mul_le_mul_of_nonneg_left h (weight_pos P i)).trans_eq ?_
  unfold weight
  ring

theorem forget (F : X → ℝ) :
    volume A.selected (fun z => F z.2) = volume A.marginal F := by
  simp only [volume,Fintype.sum_prod_type,marginal,sum_mul]
  rw [sum_comm]

theorem guessed (z : Fin s) (f : X → ℝ) :
    volume A.selected (fun u => flag (P.guess u.1 = z) * f u.2) =
      volume A.marginal (fun x => flag (P.site x = z) * f x) := by
  rw [← A.forget]
  refine sum_congr rfl ?_
  rintro ⟨i,x⟩ _
  by_cases h : A.selected (i,x) = 0
  · simp [h]
  simp only [(A.selected_support h).2.2]

theorem guess_mass (h : P.equalSites) (z : Fin s) :
    event A.selected (fun u => P.guess u.1 = z) ≤ 1/(s:ℝ) := by
  have hm : event A.selected (fun u => P.guess u.1 = z) =
      event A.marginal (fun x => P.site x = z) := by
    simpa only [event,mul_one] using A.guessed z (fun _ => 1)
  rw [hm]
  calc
    _ ≤ event (bodyLaw P) (fun x => P.site x = z) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (A.marginal_range x).2 (flag_bounds _).1
    _ = 3/2*event μ (P.atSite z) := by
      simp only [event,bodyLaw,SitePrediction.atSite,flag_and,volume,mul_sum,mul_assoc]
    _ = _ := by rw [h];unfold siteMass;ring

end Selection
end V2

#print axioms V2.body_law
#print axioms V2.Selection.marginal_range
#print axioms V2.Selection.guessed
#print axioms V2.Selection.guess_mass
end
end RegularityTowerHeight
