import Papers.RegularityTowerHeight.GroupCharge

/- v2 (4.1). Average the losses over classes, normalizing by the mass of the body. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] {T H : Type*} [Fintype T] [Fintype H] {s : ℕ}
    {μ : X → ℝ} (P : SitePrediction μ (Fin s)) (L : X → H) (M : X → T) {τ q : ℝ} (D : Scales τ)

theorem class_increment (i) :
    (losses P L M τ).mass i ≤ charge * (∑ j, (ordinary P L M D j).mass i) + charge^2*τ := by
  have he := sum_le_sum (s := univ) (fun h _ => group_charge P L M D i h)
  simp only [loss,group_sum,sum_add_distrib,← mul_sum,P.load_total] at he
  rw [sum_comm] at he
  simp only [group_sum] at he
  have ht := D.pos
  exact he.trans (add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
    ((P.part.conditional i).event_bounds _).2))

theorem total_loss :
    3/2*(P.error M τ - P.error L τ) ≤ (losses P L M τ).total := by
  rw [losses,restrict_total,SitePrediction.error,SitePrediction.error,← vol_sub]
  refine mul_le_mul_of_nonneg_left (P.part.prior.mono fun i => sub_le_iff_le_add'.mpr ?_)
    (by norm_num)
  refine (P.part.conditional i).event_union ?_
  intro x hx
  by_cases h : P.covered L τ i x
  · exact Or.inr ⟨h,fun e => hx.2 ⟨h.1,e⟩⟩
  exact Or.inl ⟨hx.1,h⟩

theorem selection_scaled (A : Selection P) :
    A.total = 3/2 * volume P.part.weight A.mass := by
  rw [Selection.sum_mass]
  simp only [volume,Selection.weight,mul_sum,mul_assoc]

theorem error_increment :
    3/2*(P.error M τ - P.error L τ) ≤
      charge * (∑ j, (ordinary P L M D j).total) + 3/2*(charge^2*τ) := by
  have h := P.part.prior.mono (class_increment P L M D)
  rw [vol_add,P.part.prior.const,vol_smul,vol_sum _ (fun j => (ordinary P L M D j).mass)] at h
  refine (total_loss P L M).trans ?_
  simp only [selection_scaled,← mul_sum]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq (by ring)
end V2

#print axioms V2.class_increment
#print axioms V2.total_loss
#print axioms V2.error_increment
end
end RegularityTowerHeight
