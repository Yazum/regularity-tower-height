import Papers.RegularityTowerHeight.ActiveMeasure

/- v2 §3.4. Change the order of integration between classes, points and copies. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y T V H K : Type*} [Fintype X] [Fintype Y] [Fintype T] [Fintype V]
    {s : ℕ} {μ : X → ℝ} {ν : Y → ℝ}
    {P : SitePrediction μ (Fin s)} {Q : SitePrediction ν (Fin s)}
    (A : Selection P) (B : Selection Q) (U : Fin s → Fin s → Prop)
    (L : X → T) (M : Y → V) {f : T → H} {g : V → K}

theorem study_class (F : P.part.Label → Q.part.Label → X → Y → ℝ) :
    study A B U F =
      volume (tensor (Selection.weight P) (Selection.weight Q)) (fun z =>
        flag (U (P.guess z.1) (Q.guess z.2)) *
          volume (tensor (A.atom z.1) (B.atom z.2)) (fun u => F z.1 z.2 u.1 u.2)) := by
  simp only [study,volume,tensor,Fintype.sum_prod_type,Selection.selected,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

variable (F G : P.part.Label → Q.part.Label → X → Y → ℝ)

theorem study_add : study A B U (fun i j x y => F i j x y + G i j x y) =
    study A B U F + study A B U G := by
  simp only [study,mul_add,vol_add]

theorem study_sub : study A B U (fun i j x y => F i j x y - G i j x y) =
    study A B U F - study A B U G := by
  simp only [study,mul_sub,vol_sub]

theorem study_smul (c : ℝ) : study A B U (fun i j x y => c * F i j x y) =
    c * study A B U F := by
  unfold study
  simp_rw [mul_left_comm (flag _) c,vol_smul]

theorem study_const (c : ℝ) : study A B U (fun _ _ _ _ => c) = c * selectedMass A B U := by
  simpa only [mul_one] using study_smul A B U (fun _ _ _ _ => 1) c

theorem study_pos (h : ∀ i j x y, 0 ≤ F i j x y) : 0 ≤ study A B U F :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (A.selected_pos _) (B.selected_pos _))
    (mul_nonneg (flag_bounds _).1 (h _ _ _ _))

theorem selectedMass_pos : 0 ≤ selectedMass A B U := study_pos _ _ _ _ fun _ _ _ _ => zero_le_one

omit [Fintype T] [Fintype V] in
theorem repeat_second (L : X → T) (M : Y → V) (W : Copies T V → ℝ)
    (i : P.part.Label) (j : Q.part.Label) (x : X) (y : Y) :
    second A.repeatPoint B.repeatPoint L M W i j x y = W ((L x,L x),(M y,M y)) := by
  simp [second,volume,tensor,Fintype.sum_prod_type,Selection.repeatPoint,flag]
end V2

#print axioms V2.study_class
#print axioms V2.study_pos
#print axioms V2.repeat_second
end
end RegularityTowerHeight
