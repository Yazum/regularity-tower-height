import Papers.RegularityTowerHeight.WeightedPair

/- v2 Lemma 2.2. The joint mass constraint pays for all denominators by Cauchy–Schwarz. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory
universe u v
variable {L : ℕ} [NeZero L] {δ : ℝ}
    {X : Fin L → Type u} {Y : Fin L → Type v}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (X i)) (ν : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (D : ∀ i, X i × Y i → ℝ)

def mixtureCap (δ : ℝ) (w z : Draws L) :=
  2*δ^2 * ∑ i, cyclic w i * cyclic z i *
    lambdaSq (μ i) (ν i) (D i) (ceilingAt δ w) (ceilingAt δ z)

def combination (w z : Draws L) (T : ∀ i, Trial (μ i) (ν i)) :=
  ∑ i, cyclic w i * cyclic z i * |(T i).pairing (D i)|

theorem combination_sq (hd : ∀ i, MemLp (D i) 2 ((μ i).prod (ν i))) (hδ : 0 < δ)
    (w z : Draws L) (T : ∀ i, Trial (μ i) (ν i))
    (hf : ∑ i, cyclic w i * (T i).left ≤ δ) (hg : ∑ i, cyclic z i * (T i).right ≤ δ) :
    (combination μ ν D w z T)^2 ≤ mixtureCap μ ν D δ w z := by
  let P := fun i => cyclic w i * (T i).left
  let Q := fun i => cyclic z i * (T i).right
  let E := fun i => cyclic w i * cyclic z i *
    lambdaSq (μ i) (ν i) (D i) (ceilingAt δ w) (ceilingAt δ z)
  have hp (i) : 0 ≤ P i := mul_nonneg ((cyclic_law w).pos i) (mass_nonneg (T i).hf)
  have hq (i) : 0 ≤ Q i := mul_nonneg ((cyclic_law z).pos i) (mass_nonneg (T i).hg)
  have he (i) : 0 ≤ δ * E i :=
    mul_nonneg hδ.le (mul_nonneg (mul_nonneg ((cyclic_law w).pos i) ((cyclic_law z).pos i))
      (lambda_nonneg (hd i) (dyad_pos hδ _) (dyad_pos hδ _)))
  have hsum : ∑ i, (P i + Q i) ≤ 2*δ := by
    rw [sum_add_distrib,two_mul]
    exact add_le_add hf hg
  unfold combination
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => add_nonneg (hp i) (hq i))
    (fun i _ => he i) (fun i _ => weighted_pairing (hd i) hδ w z i (T i)
      ((single_le_sum (fun j _ => hp j) (mem_univ i)).trans hf)
      ((single_le_sum (fun j _ => hq j) (mem_univ i)).trans hg))).trans ?_
  refine (mul_le_mul_of_nonneg_right hsum (sum_nonneg fun i _ => he i)).trans_eq ?_
  change 2 * δ * (∑ i, δ * E i) = 2 * δ^2 * ∑ i, E i
  rw [← mul_sum]
  ring
end V2

#print axioms V2.combination_sq
end
end RegularityTowerHeight
