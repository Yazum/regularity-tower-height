import Papers.RegularityTowerHeight.CancelTests
import Papers.RegularityTowerHeight.StudyOrder

/- v2 (3.8). Evaluate a function with explicit old labels on each conditional product. -/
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
theorem local_formula [Fintype H] [Fintype K] (f : T → H) (g : V → K)
    (i : P.part.Label) (j : Q.part.Label) (F : H → K → X → Y → ℝ) :
    volume (tensor (A.atom i) (B.atom j))
        (fun z => D.signal f g (L z.1) (M z.2) * F (f (L z.1)) (g (M z.2)) z.1 z.2) =
      ∑ h, ∑ k, bit (D.D (h,k)) * volume (tensor (rowTest A L f D i h k)
        (colTest B M g D j h k)) (fun z => F h k z.1 z.2) := by
  rw [local_law A B L M i j D f g (fun x y => F (f (L x)) (g (M y)) x y)]
  refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => congrArg (bit (D.D (h,k)) * ·) ?_
  refine sum_congr rfl fun z _ => ?_
  by_cases h₁ : f (L z.1) = h
  · by_cases h₂ : g (M z.2) = k
    · simp only [h₁,h₂]
    simp [tensor,colTest,probe,flag,h₂]
  simp [tensor,rowTest,probe,flag,h₁]

theorem compare_probes [Fintype H] [Fintype K] (f : T → H) (g : V → K)
    (F G : P.part.Label → Q.part.Label → H → K → X → Y → ℝ)
    (hfg : ∀ i j h k, volume (tensor (rowTest A L f D i h k) (colTest B M g D j h k))
      (fun z => F i j h k z.1 z.2) ≤
      volume (tensor (rowTest A L f D i h k) (colTest B M g D j h k))
      (fun z => G i j h k z.1 z.2)) :
    charged A B U L M D f g (fun i j x y => F i j (f (L x)) (g (M y)) x y) ≤
    charged A B U L M D f g (fun i j x y => G i j (f (L x)) (g (M y)) x y) := by
  apply study_compare
  intro i j
  rw [local_formula A B L M D f g i j (F i j),local_formula A B L M D f g i j (G i j)]
  exact sum_le_sum fun h _ => sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (hfg i j h k) (bounded_bit _).1
end V2

#print axioms V2.local_formula
#print axioms V2.compare_probes
end
end RegularityTowerHeight
