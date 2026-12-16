import Papers.RegularityTowerHeight.SecondMoment

/- v2 (3.13). Expand the interference in the activation integral as a double sum. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y T V H K : Type*} [Fintype X] [Fintype Y]
    {s : ℕ} {μ : X → ℝ} {ν : Y → ℝ}
    {P : SitePrediction μ (Fin s)} {Q : SitePrediction ν (Fin s)}
    (A : Selection P) (B : Selection Q) (U : Fin s → Fin s → Prop)
    (L : X → T) (M : Y → V) {f : T → H} {g : V → K}
    (D : Tables T V H K)
variable (f : T → H) (g : V → K) {I : Type*} (J : Finset I)
    (F : I → X → Y → ℝ) (γ : ℝ)

theorem expand_noise :
    charged A B U L M D f g (fun _ _ x y => (γ*∑ i ∈ J, F i x y)^2) =
      γ^2 * ∑ i ∈ J, ∑ j ∈ J,
        charged A B U L M D f g (fun _ _ x y => F i x y * F j x y) := by
  have he (x y) : (γ*∑ i ∈ J, F i x y)^2 =
      γ^2 * ∑ i ∈ J, ∑ j ∈ J, F i x y * F j x y := by
    rw [mul_pow,sq (∑ i ∈ J, F i x y),sum_mul_sum]
  simp only [he]
  simp only [charged,study,volume,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun z _ => by ring

theorem active_nonneg : 0 ≤ activeMass A B U L M f g D :=
  study_pos A B U _ fun _ _ _ _ => signal_pos f g D _ _
end V2

#print axioms V2.expand_noise
#print axioms V2.active_nonneg
end
end RegularityTowerHeight
