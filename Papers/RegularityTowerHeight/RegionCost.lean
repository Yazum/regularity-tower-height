import Papers.RegularityTowerHeight.ClassSignal
import Papers.RegularityTowerHeight.Gram

/- v2 (3.11). Weighted Cauchy over the chosen region of ordered class pairs. -/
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
    {D : Tables T V H K} {d p q r : ℝ}

def regionWeight (P : SitePrediction μ (Fin s)) (Q : SitePrediction ν (Fin s))
    (U : Fin s → Fin s → Prop) (z : P.part.Label × Q.part.Label) :=
  Selection.weight P z.1 * Selection.weight Q z.2 *
    flag (U (P.guess z.1) (Q.guess z.2))

def regionCost (P : SitePrediction μ (Fin s)) (Q : SitePrediction ν (Fin s))
    (U : Fin s → Fin s → Prop) (Z : P.part.Label → Q.part.Label → Prop) :=
  volume (regionWeight P Q U) (fun z => flag (Z z.1 z.2))

theorem region_pos (z) : 0 ≤ regionWeight P Q U z :=
  mul_nonneg (mul_nonneg (Selection.weight_pos _ _) (Selection.weight_pos _ _)) (flag_bounds _).1

theorem region_range (Z : P.part.Label → Q.part.Label → Prop) :
    0 ≤ regionCost P Q U Z ∧ regionCost P Q U Z ≤ 9/4 := by
  refine ⟨sum_nonneg fun _ _ => mul_nonneg (region_pos _ _) (flag_bounds _).1,?_⟩
  calc
    _ ≤ ∑ z : P.part.Label × Q.part.Label, Selection.weight P z.1 * Selection.weight Q z.2 := by
      refine sum_le_sum fun z _ => ?_
      exact (mul_le_of_le_one_right (region_pos U z) (flag_bounds _).2).trans
        (mul_le_of_le_one_right (mul_nonneg (Selection.weight_pos _ _) (Selection.weight_pos _ _))
          (flag_bounds _).2)
    _ = 9/4 := by
      simp only [Fintype.sum_prod_type,← mul_sum,← sum_mul,Selection.weight,
        P.part.prior.total,Q.part.prior.total]
      norm_num

omit [Fintype T] [Fintype V] in
theorem charge_class (D : Tables T V H K) (f : T → H) (g : V → K)
    (F : P.part.Label → Q.part.Label → ℝ) :
    charged A B U L M D f g (fun i j _ _ => F i j) =
      dot (regionWeight P Q U) (fun z => F z.1 z.2)
        (fun z => classSignal A B (fun x y => D.signal f g (L x) (M y)) z.1 z.2) := by
  rw [charged,study_class]
  refine sum_congr rfl fun z _ => ?_
  simp only [regionWeight,classSignal,tensor,volume,mul_sum]
  exact sum_congr rfl fun u _ => by ring

omit [Fintype T] [Fintype V] in
theorem charge_bad (D : Tables T V H K) (f : T → H) (g : V → K)
    (Z : P.part.Label → Q.part.Label → Prop) {C : ℝ}
    (hc : charged A B U L M D f g (fun i j _ _ =>
      classSignal A B (fun x y => D.signal f g (L x) (M y)) i j) ≤ C) :
    (charged A B U L M D f g (fun i j _ _ => flag (Z i j)))^2 ≤ regionCost P Q U Z * C := by
  rw [charge_class A B U L M D f g (fun i j => flag (Z i j))]
  rw [charge_class A B U L M D f g (classSignal A B (fun x y => D.signal f g (L x) (M y)))] at hc
  refine (dot_cauchy (region_pos U) _ _).trans ?_
  have he : dot (regionWeight P Q U) (fun z => flag (Z z.1 z.2))
      (fun z => flag (Z z.1 z.2)) = regionCost P Q U Z := by
    exact sum_congr rfl fun z _ => by by_cases h : Z z.1 z.2 <;> simp [flag,h]
  rw [he]
  exact mul_le_mul_of_nonneg_left hc (region_range U Z).1
end V2

#print axioms V2.region_range
#print axioms V2.charge_class
#print axioms V2.charge_bad
end
end RegularityTowerHeight
