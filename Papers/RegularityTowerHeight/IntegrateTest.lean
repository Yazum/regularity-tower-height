import Papers.RegularityTowerHeight.DetectionEvent
import Papers.RegularityTowerHeight.ProbeLaw

/- v2 §3.4. Integrate the conditional row mean under the activation measure. -/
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
theorem integrate_test [Fintype H] [Fintype K] (f : T → H) (g : V → K) (W : X × Y → ℝ) :
    charged A B U L M D f g (fun i _ x y =>
      testAverage W (rowTest A L f D i (f (L x)) (g (M y))) y) =
    charged A B U L M D f g (fun _ _ x y => W (x,y)) := by
  rw [charged,charged,study_class,study_class]
  refine congrArg _ (funext fun z => ?_)
  apply congrArg (flag _ * ·)
  rw [local_formula A B L M D f g z.1 z.2
    (fun h k _ y => testAverage W (rowTest A L f D z.1 h k) y),
    local_law A B L M z.1 z.2 D f g (fun x y => W (x,y))]
  refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => congrArg (bit (D.D (h,k)) * ·) ?_
  rw [vol_product,vol_product,vol_comm (rowTest A L f D z.1 h k),vol_comm (rowTest A L f D z.1 h k)]
  refine congrArg _ (funext fun y => ?_)
  have hr := probe_range A (fun x => f (L x)) z.1 h (fun x => bit (D.P (L x,k)))
    (fun _ => bounded_bit _)
  simp only [testAverage]
  conv_lhs =>
    rw [volume,← sum_mul]
  exact full_average (fun x => (hr x).1) (fun x => W (x,y))
end V2

#print axioms V2.integrate_test
end
end RegularityTowerHeight
