import Papers.RegularityTowerHeight.GridAxis
import Papers.RegularityTowerHeight.TensorDecay
import Papers.RegularityTowerHeight.LambdaValue
import Papers.RegularityTowerHeight.GramSup
import Papers.RegularityTowerHeight.HilbertGram

/- v2 (2.3). Signed L² data on arbitrary product probability spaces, all integer scales. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {a b : ℝ} {D : X × Y → ℝ}

theorem gram_values (hd : MemLp D 2 (μ.prod ν)) (ha : 0 < a) (hb : 0 < b)
    (s : Finset Index) (c : Index → ℝ)
    (hc : ∀ p, c p ∈ testValues μ ν D (dyad a p.1) (dyad b p.2)) :
    ∑ p ∈ s, c p ≤ 256 * ∫ z, D z ^ 2 ∂μ.prod ν := by
  simp only [testValues,Set.mem_setOf_eq] at hc
  choose T hT ht using hc
  let v (p : Index) := (T p).vector (dyad a p.1) (dyad b p.2)
  have hr (p : Index) : ∑ q ∈ s, |inner ℝ (v p) (v q)| ≤ 256 :=
    (sum_le_sum fun q _ => gram_overlap (p := p) (q := q) ha hb (T p) (T q)
      (hT p) (hT q)).trans (row_sum p s)
  have he := gram_l2 s v (fun i _ => hr i) (hd.toLp D)
  rw [scalar_inner] at he
  simp_rw [sq] at he ⊢
  refine le_trans (le_of_eq (sum_congr rfl fun p _ => ?_)) he
  unfold v
  rw [ht p,Trial.readout _ hd,sq]

theorem gram_finite (hd : MemLp D 2 (μ.prod ν)) (ha : 0 < a) (hb : 0 < b) (s : Finset Index) :
    ∑ p ∈ s, lambdaSq μ ν D (dyad a p.1) (dyad b p.2) ≤
      256 * ∫ z, D z ^ 2 ∂μ.prod ν :=
  sum_sup (fun p : Index => testValues μ ν D (dyad a p.1) (dyad b p.2))
    (fun p => values_nonempty μ ν D (dyad_pos ha p.1) (dyad_pos hb p.2))
    s _ (gram_values hd ha hb s)

theorem values_bound (hd : MemLp D 2 (μ.prod ν)) (ha : 0 < a) (hb : 0 < b) :
    BddAbove (testValues μ ν D a b) := by
  refine ⟨256 * ∫ z, D z ^ 2 ∂μ.prod ν,fun x hx => ?_⟩
  let F (p : Index) := testValues μ ν D (dyad a p.1) (dyad b p.2)
  have hn (p) : (F p).Nonempty := values_nonempty μ ν D (dyad_pos ha _) (dyad_pos hb _)
  choose c hc using hn
  have hh (p) : Function.update c (0,0) x p ∈ F p := by
    by_cases he : p = (0,0)
    · subst p
      simpa [F,dyad] using hx
    simpa [he] using hc p
  simpa using gram_values hd ha hb {(0,0)} _ hh

theorem lambda_nonneg (hd : MemLp D 2 (μ.prod ν)) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ lambdaSq μ ν D a b := by
  obtain ⟨x,hx⟩ := values_nonempty μ ν D ha hb
  refine le_trans ?_ (le_csSup (values_bound hd ha hb) hx)
  obtain ⟨T,_,rfl⟩ := hx
  exact sq_nonneg _

theorem signed_gram (hd : MemLp D 2 (μ.prod ν)) (ha : 0 < a) (hb : 0 < b) :
    Summable (fun p : Index => lambdaSq μ ν D (dyad a p.1) (dyad b p.2)) ∧
    ∑' p : Index, lambdaSq μ ν D (dyad a p.1) (dyad b p.2) ≤
        256 * ∫ z, D z ^ 2 ∂μ.prod ν := by
  have hn (p : Index) := lambda_nonneg hd (dyad_pos ha p.1) (dyad_pos hb p.2)
  exact ⟨summable_of_sum_le hn (gram_finite hd ha hb),
    Real.tsum_le_of_sum_le hn (gram_finite hd ha hb)⟩
end V2

#print axioms V2.gram_finite
#print axioms V2.lambda_nonneg
#print axioms V2.signed_gram
end
end RegularityTowerHeight
