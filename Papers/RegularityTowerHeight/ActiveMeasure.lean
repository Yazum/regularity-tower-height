import Papers.RegularityTowerHeight.SiteMarginals

/- v2 §3.4. Pass the uniform two-copy bounds to class-dependent samples over active site pairs. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y T V : Type*} [Fintype X] [Fintype Y] [Fintype T] [Fintype V]
    {s : ℕ} {μ : X → ℝ} {ν : Y → ℝ}
    {P : SitePrediction μ (Fin s)} {Q : SitePrediction ν (Fin s)}
    (A : Selection P) (B : Selection Q)
    (U : Fin s → Fin s → Prop)

def study (F : P.part.Label → Q.part.Label → X → Y → ℝ) :=
  volume (tensor A.selected B.selected) fun z =>
    flag (U (P.guess z.1.1) (Q.guess z.2.1)) * F z.1.1 z.2.1 z.1.2 z.2.2

def selectedMass := study A B U (fun _ _ _ _ => 1)

theorem study_mono {F G : P.part.Label → Q.part.Label → X → Y → ℝ}
    (h : ∀ i j x y, A.atom i x ≠ 0 → B.atom j y ≠ 0 → U (P.guess i) (Q.guess j) →
      F i j x y ≤ G i j x y) : study A B U F ≤ study A B U G := by
  apply sum_le_sum
  rintro ⟨⟨i,x⟩,j,y⟩ _
  by_cases hx : A.atom i x = 0
  · simp [tensor,Selection.selected,hx]
  by_cases hy : B.atom j y = 0
  · simp [tensor,Selection.selected,hy]
  by_cases hu : U (P.guess i) (Q.guess j)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h i j x y hx hy hu)
      (flag_bounds _).1) (mul_nonneg (A.selected_pos _) (B.selected_pos _))
  simp [flag,hu]

variable {A B} (R : Redraw A) (S : Redraw B) (L : X → T) (K : Y → V)

def second (D : Copies T V → ℝ) (i : P.part.Label) (j : Q.part.Label) (x : X) (y : Y) :=
  volume (tensor (R.kernel i x) (S.kernel j y))
    (fun z => D ((L x,L z.1),(K y,K z.2)))

omit [Fintype T] [Fintype V] in
theorem study_second (D : Copies T V → ℝ) :
    study A B U (second R S L K D) =
      volume (tensor R.joint S.joint) (fun z =>
        flag (U (copySite P z.1) (copySite Q z.2)) *
          D (copyType (P := P) L z.1,copyType (P := Q) K z.2)) := by
  simp only [study,second,volume,Fintype.sum_prod_type,tensor,Redraw.joint,Selection.selected,
    mul_sum,copySite,copyType,bothMap]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x' _ => sum_congr rfl fun y' _ => by ring

theorem estimate_second [NeZero s] (hl : SiteUniform P L) (hk : SiteUniform Q K)
    (D : Copies T V → ℝ) {r : ℝ}
    (hd : ∀ u v, Subcoupling u → Subcoupling v → |volume (tensor u v) D| ≤ r) :
    |study A B U (second R S L K D)| ≤ r := by
  rw [study_second]
  refine localize (a := copySite P) (b := copySite Q)
    (D := fun z => D (copyType (P := P) L z.1,copyType (P := Q) K z.2))
    (fun z => flag (U z.1 z.2)) (fun _ => flag_bounds _) ?_
  intro i j
  have ht := hd _ _ (R.at_types hl i) (S.at_types hk j)
  rwa [volume_image₂] at ht
end V2

#print axioms V2.study_mono
#print axioms V2.study_second
#print axioms V2.estimate_second
end
end RegularityTowerHeight
