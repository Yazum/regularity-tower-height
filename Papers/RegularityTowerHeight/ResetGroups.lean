import Papers.RegularityTowerHeight.ResetSelection
import Papers.RegularityTowerHeight.Reference
import Papers.RegularityTowerHeight.Overlap

/- v2 §3.5. Check both group conditions and the reference-slice test for a reset. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] {T H : Type*} [Fintype T] {s : ℕ}
    {μ : X → ℝ} (P : SitePrediction μ (Fin s)) (L : X → T) {τ c : ℝ}

theorem col_groups :
    LowerGroups (resetCol P L τ) L id τ 1 ∧ UpperGroups (resetCol P L τ) L id 1 1 := by
  refine ⟨fun i t => ?_,fun i t => ?_,fun i t => ?_⟩
  · change groupMass _ L _ = _ ∨ _ ≤ groupMass _ L _
    rw [reset_col_group,div_one]
    split
    next h => exact Or.inr (mem_filter.mp h).2
    exact Or.inl rfl
  · exact (group_le_one P (resetCol P L τ) L i t).trans (by norm_num)
  · simpa using group_le_one P (resetCol P L τ) L i t

theorem row_groups (ht : 0 < τ) (hc : 0 < c) (hc' : c ≤ 1) :
    LowerGroups (resetRow P L τ c) L (fun _ => ()) τ (τ/c) ∧
      UpperGroups (resetRow P L τ c) L (fun _ => ()) 1 (τ/c) := by
  refine ⟨fun i h => ?_,fun i h => ?_,fun i t => ?_⟩
  · cases h
    have he : groupMass ((resetRow P L τ c).atom i) (fun _ => ()) () =
        (resetRow P L τ c).mass i := by simp [groupMass,Selection.mass,volume,flag]
    rw [he,eligible_mass,show τ/(τ/c) = c by field_simp]
    split
    next h => exact Or.inr h
    exact Or.inl rfl
  · exact (group_le_one P (resetRow P L τ c) (fun _ => ()) i h).trans (by norm_num)
  rw [one_mul]
  refine le_trans ?_ (show τ ≤ τ/c from (le_div_iff₀ hc).mpr
    (mul_le_of_le_one_right ht.le hc'))
  by_cases hh : P.load L i t < τ
  · exact (restrict_load P L _ _ i t).trans hh.le
  have he : groupMass ((resetRow P L τ c).atom i) L t = 0 := by
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : (resetRow P L τ c).atom i x = 0
    · rw [hx,zero_mul]
    have hne : L x ≠ t := fun e => hh (e ▸ (reset_row_support P L i x hx).2)
    simp [flag,hne]
  exact he.le.trans ht.le

theorem row_reference (ht : 0 < τ) (hc : 0 < c) (hi : 0 < P.threshold)
    (h : τ/P.threshold + τ/c ≤ 1/50) :
    Reference (resetRow P L τ c) L (fun _ => ()) (τ/c) := by
  intro i x hx
  obtain ⟨hv,hl⟩ := reset_row_support P L i x hx
  rw [slice_group P L hv]
  refine le_trans (add_le_add ?_ ?_) h
  · exact div_le_div₀ ht.le hl.le hi hv
  apply mul_le_of_le_one_right (div_nonneg ht.le hc.le)
  have hlaw := given_law (P.part.conditional i) (hi.trans_le hv)
  exact (hlaw.event_bounds _).2
end V2

#print axioms V2.col_groups
#print axioms V2.row_groups
#print axioms V2.row_reference
end
end RegularityTowerHeight
