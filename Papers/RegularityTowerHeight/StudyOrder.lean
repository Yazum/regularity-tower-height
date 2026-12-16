import Papers.RegularityTowerHeight.Study

/- Comparison after conditioning on a class pair and either of its points. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y : Type*} [Fintype X] [Fintype Y] {s : ℕ}
    {μ : X → ℝ} {ν : Y → ℝ} {P : SitePrediction μ (Fin s)} {Q : SitePrediction ν (Fin s)}
    (A : Selection P) (B : Selection Q) (U : Fin s → Fin s → Prop)
    {F G : P.part.Label → Q.part.Label → X → Y → ℝ}

theorem study_compare
    (h : ∀ i j, volume (tensor (A.atom i) (B.atom j)) (fun z => F i j z.1 z.2) ≤
      volume (tensor (A.atom i) (B.atom j)) (fun z => G i j z.1 z.2)) :
    study A B U F ≤ study A B U G := by
  rw [study_class,study_class]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h _ _) (flag_bounds _).1)
    (mul_nonneg (Selection.weight_pos _ _) (Selection.weight_pos _ _))

theorem study_rows {c : ℝ}
    (h : ∀ i j y, volume (A.atom i) (fun x => F i j x y) ≤
      c * volume (A.atom i) (fun x => G i j x y)) :
    study A B U F ≤ c * study A B U G := by
  rw [← study_smul]
  apply study_compare
  intro i j
  rw [vol_product,vol_product,vol_comm (A.atom i),vol_comm (A.atom i)]
  simp only [vol_smul]
  rw [← vol_smul]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h i j y) (B.atom_pos j y)

theorem study_cols {c : ℝ}
    (h : ∀ i j x, volume (B.atom j) (F i j x) ≤ c * volume (B.atom j) (G i j x)) :
    study A B U F ≤ c * study A B U G := by
  rw [← study_smul]
  apply study_compare
  intro i j
  rw [vol_product,vol_product]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (A.atom_pos i x)
  simp only [vol_smul]
  exact h i j x
end V2

#print axioms V2.study_compare
#print axioms V2.study_rows
#print axioms V2.study_cols
end
end RegularityTowerHeight
