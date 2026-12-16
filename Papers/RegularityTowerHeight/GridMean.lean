import Papers.RegularityTowerHeight.WeightedPair

/- v2 Lemma 2.2. Evaluate the expectation for a single index without any remaining tests. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {L : ℕ} [NeZero L] {δ : ℝ} {D : X × Y → ℝ}

def gridIndex {r : ℕ} (p : Grid r r) : Index := (p.1.val,p.2.val)

theorem grid_inj {r : ℕ} : Function.Injective (gridIndex (r := r)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  simp [gridIndex] at he
  exact Prod.ext (Fin.ext he.1) (Fin.ext he.2)

theorem grid_mean (hd : MemLp D 2 (μ.prod ν)) (hδ : 0 < δ) (i : Fin L) :
    mean₂ (uniform (Draws L)) (fun w z => cyclic w i * cyclic z i *
      lambdaSq μ ν D (ceilingAt δ w) (ceilingAt δ z)) ≤
    (1/((L:ℝ)*scales L))^2 * (256 * ∫ x, D x ^ 2 ∂μ.prod ν) := by
  let F (p : Index) := lambdaSq μ ν D (dyad δ p.1) (dyad δ p.2)
  have h := gram_finite hd hδ hδ (univ.image (gridIndex (r := scales L)))
  rw [sum_image grid_inj.injOn] at h
  exact (pair_exposure i (fun p => F (gridIndex p))).trans_le
    (mul_le_mul_of_nonneg_left h (sq_nonneg _))
end V2

#print axioms V2.grid_inj
#print axioms V2.grid_mean
end
end RegularityTowerHeight
