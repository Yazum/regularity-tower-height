import Papers.RegularityTowerHeight.WeightedCombination
import Papers.RegularityTowerHeight.GridMean

/- v2 Lemma 2.2. Each pair of independent draws has its own supremum over the fractional tests. -/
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

def responses (δ : ℝ) (w z : Draws L) : Set ℝ :=
  {r | ∃ T : ∀ i, Trial (μ i) (ν i), (∑ i, cyclic w i * (T i).left) ≤ δ ∧
    (∑ i, cyclic z i * (T i).right) ≤ δ ∧ r = combination μ ν D w z T}

def responseMax (δ : ℝ) (w z : Draws L) := sSup (responses μ ν D δ w z)

variable (hd : ∀ i, MemLp (D i) 2 ((μ i).prod (ν i))) (hδ : 0 < δ)
include hd hδ

theorem maximum_sq (w z : Draws L) :
    (responseMax μ ν D δ w z)^2 ≤ mixtureCap μ ν D δ w z := by
  have hn : (0:ℝ) ∈ responses μ ν D δ w z := by
    let T : ∀ i, Trial (μ i) (ν i) := fun _ =>
      ⟨fun _ => 0,fun _ => 0,⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩,
        measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
    refine ⟨T,?_,?_,?_⟩ <;>
      simp [combination,T,Trial.left,Trial.right,Trial.raw,Trial.pairing,hδ.le]
  have hs (x : ℝ) (hx : x ∈ responses μ ν D δ w z) :
      x^2 ≤ mixtureCap μ ν D δ w z := by
    obtain ⟨T,hf,hg,rfl⟩ := hx
    exact combination_sq μ ν D hd hδ w z T hf hg
  have hb := (sq_nonneg _).trans (hs 0 hn)
  have hu (x : ℝ) (hx : x ∈ responses μ ν D δ w z) :
      x ≤ Real.sqrt (mixtureCap μ ν D δ w z) := Real.le_sqrt_of_sq_le (hs _ hx)
  have hl : 0 ≤ responseMax μ ν D δ w z := le_csSup ⟨_,hu⟩ hn
  exact (Real.le_sqrt hl hb).mp (csSup_le ⟨_,hn⟩ hu)

theorem mixture :
    mean₂ (uniform (Draws L)) (fun w z => (responseMax μ ν D δ w z)^2) ≤
      512*δ^2/((L:ℝ)*scales L)^2 * ∑ i, ∫ x, D i x ^ 2 ∂(μ i).prod (ν i) := by
  refine (mean₂_mono uniform_nonneg (maximum_sq μ ν D hd hδ)).trans ?_
  unfold mixtureCap
  rw [mean₂_mul,mean₂_sum _ (fun i w z => cyclic w i * cyclic z i *
    lambdaSq (μ i) (ν i) (D i) (ceilingAt δ w) (ceilingAt δ z))]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => grid_mean (hd i) hδ i)
    (by positivity : 0 ≤ 2*δ^2)).trans_eq ?_
  rw [← mul_sum,← mul_sum,div_pow]
  ring
end V2

#print axioms V2.maximum_sq
#print axioms V2.mixture
end
end RegularityTowerHeight
