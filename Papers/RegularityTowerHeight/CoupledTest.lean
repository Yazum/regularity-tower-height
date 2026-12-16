import Papers.RegularityTowerHeight.BlockPlan
import Papers.RegularityTowerHeight.StepBridge

/- v2 §5.1. Lift the block coupling by conditioning at each endpoint. Test mass is exact. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] [DecidableEq X] {H : Cells X}
    {a b x : X → ℝ} {τ : ℝ}

theorem block_marginal_law (H : Cells X) (h : Law a) : Law (localMass H a) :=
  ⟨fun _ => sum_nonneg fun i _ => h.pos i,(sum_local H a).trans h.total⟩

theorem coupled_test (ha : Law a) (hb : Law b)
    (P : BlockPlan (localMass H a) (localMass H b) τ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ a i) :
    ∃ y z : X → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ b i) ∧ (∑ i, y i) = ∑ i, x i ∧
      (∀ i, 0 ≤ z i) ∧ Dominated H z x ∧ Dominated H z y ∧
      (∑ i, x i) - ∑ i, z i ≤ τ := by
  have h (i : H.parts) : 0 ≤ localMass H x i ∧ localMass H x i ≤ localMass H a i :=
    ⟨sum_nonneg fun j _ => (hx j).1,sum_le_sum fun j _ => (hx j).2⟩
  obtain ⟨v,w,hv,he,hw,hh⟩ := P.test (block_marginal_law H ha) h
  obtain ⟨y,hy,ey⟩ := lift_local H hb.pos hv
  obtain ⟨z,hz,ez⟩ := lift_local H (fun j => (hx j).1) (a := w)
    (fun i => ⟨(hw i).1,(hw i).2.1⟩)
  refine ⟨y,z,hy,?_,fun j => (hz j).1,?_,?_,?_⟩
  · rw [← sum_local H y,ey,he,sum_local]
  · intro i
    rw [ez]
    exact (hw i).2.1
  · intro i
    rw [ez,ey]
    exact (hw i).2.2
  · rw [← sum_local H z,ez]
    rw [sum_local] at hh
    exact hh

variable {V : X × X → ℝ} {y z w u v : X → ℝ}

theorem step_between (hc : constantOn (blocks H H) V) (hv : Bounded V)
    (hx : ∀ t, 0 ≤ x t) (hw : ∀ t, 0 ≤ w t)
    (ha : Dominated H z x) (hb : Dominated H w y) :
    volume (tensor z w) V ≤ volume (tensor x y) V := by
  choose rep hr using label_surj H
  rw [local_tensor H x y V hc rep hr,local_tensor H z w V hc rep hr]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (mul_le_mul (ha i.1) (hb i.2) (sum_nonneg fun t _ => hw t)
      (sum_nonneg fun t _ => hx t)) (hv _).1
end V2

#print axioms V2.block_marginal_law
#print axioms V2.coupled_test
#print axioms V2.step_between
end
end RegularityTowerHeight
