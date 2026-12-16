import Papers.RegularityTowerHeight.RegionCost
import Papers.RegularityTowerHeight.DetectionEvent

/- v2 §§3.5, 4.2. Disjoint regions charge each bad ordered pair at most once. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y T V H K : Type*} [Fintype X] [Fintype Y]
    {s : ℕ} {μ : X → ℝ} {ν : Y → ℝ}
    {P : SitePrediction μ (Fin s)} {Q : SitePrediction ν (Fin s)}

variable {I : Type*} (W : X × Y → ℝ) (a ε : ℝ)

theorem region_sum (P : SitePrediction μ (Fin s)) (Q : SitePrediction ν (Fin s))
    (J : Finset I) (U : I → Fin s → Fin s → Prop)
    (h : ∀ z t, (∑ i ∈ J, flag (U i z t)) ≤ 1) :
    (∑ i ∈ J, regionCost P Q (U i) (badClasses P Q W a ε)) ≤
      9/4 * P.part.cost Q.part W a a ε := by
  unfold regionCost SplitLaw.cost expense
  simp only [volume,Fintype.sum_prod_type,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  have hc := h (P.guess i) (Q.guess j)
  have hh : flag (badClasses P Q W a ε i j) ≤ loss W a a ε (P.part.post i) (Q.part.post j) := by
    unfold loss
    split
    next h' => simp [flag,badClasses,h']
    exact (flag_bounds _).2
  have hm := (mul_le_of_le_one_left (flag_bounds _).1 hc).trans hh
  have hu := mul_le_mul_of_nonneg_left hm
    (mul_nonneg (Selection.weight_pos P i) (Selection.weight_pos Q j))
  simp only [regionWeight,← sum_mul,← mul_sum]
  rw [mul_assoc]
  refine hu.trans_eq ?_
  unfold Selection.weight
  ring

theorem region_le (P : SitePrediction μ (Fin s)) (Q : SitePrediction ν (Fin s))
    (U : Fin s → Fin s → Prop) :
    regionCost P Q U (badClasses P Q W a ε) ≤ 9/4 * P.part.cost Q.part W a a ε := by
  simpa using region_sum W a ε P Q ({()} : Finset Unit) (fun _ => U)
    (fun z t => by simpa using (flag_bounds (U z t)).2)
end V2

#print axioms V2.region_sum
#print axioms V2.region_le
end
end RegularityTowerHeight
