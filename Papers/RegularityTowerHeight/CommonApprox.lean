import Papers.RegularityTowerHeight.AlternatingUpper
import Papers.RegularityTowerHeight.DiagonalRate
import Papers.RegularityTowerHeight.SymUniform
import Papers.RegularityTowerHeight.ClosePartition

/- v2 §§1.4, 2.4. Reduce the general divisible case to a finite uniform symmetric kernel, to any prescribed cut accuracy. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {W : X × X → ℝ} {ξ : ℝ}

theorem approximate_common (hμ : Divisible μ) (h : Kernel W)
    (hs : ∀ z, W z.swap = W z) (hξ : 0 < ξ) :
    ∃ (N : ℕ) (_ : NeZero N) (f : X → Fin N) (M : Fin N × Fin N → ℝ),
      Visible f ∧ (∀ i, lump μ f Set.univ i = uniform (Fin N) i) ∧ Bounded M ∧
        (∀ z, M z.swap = M z) ∧ Close μ μ W (pull M f f) ξ := by
  let t := min (ξ/4) commonThreshold
  have ht : 0 < t := lt_min (by positivity) commonThreshold_pos
  have ht' := diagonal_small ht (min_le_right _ _)
  obtain ⟨m,_,n,_,P,Q,hb⟩ := set_upper (ht'.mono (by norm_num))
    (ht'.2.1.trans (by norm_num)) X X μ μ W h.meas h.bounds
  obtain ⟨a,b,D,ha,hb',hd,hc⟩ := close_partition ht h P Q hb
  let g := fun x => (a x,b x)
  have hg : Visible g := by
    intro z
    rcases z with ⟨i,j⟩
    convert (ha i).inter (hb' j) using 1
    ext x; simp [g]
  let F := fun z : (Fin m × Fin n) × (Fin m × Fin n) => D (z.1.1,z.2.2)
  haveI := nonempty_of_isProbabilityMeasure μ
  haveI : Nonempty (Fin m × Fin n) := ⟨g (Classical.arbitrary X)⟩
  obtain ⟨N,hN,f,M,hf,hf',hM,hu⟩ := approximate_uniform hμ hg (D := F) (fun _ => hd _) (half_pos hξ)
  refine ⟨N,hN,f,sym M,hf,hf',sym_bounds hM,symmetric M,?_⟩
  have ht₁ : t ≤ ξ/4 := min_le_left _ _
  apply close_sym hs (pull_kernel hf hM)
  intro S T hS hT
  have h₁ : Close μ μ W (pull F g g) (2*t) := hc
  exact (h₁.trans hu S T hS hT).trans (by linarith only [ht₁])
end Measured
end V2

#print axioms V2.Measured.approximate_common
end
end RegularityTowerHeight
