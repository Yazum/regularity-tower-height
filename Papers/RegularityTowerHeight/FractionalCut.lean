import Papers.RegularityTowerHeight.FractionalSide

/- v2 Lemma 2.1. For each cell separately allow arbitrary independent [0,1]-valued tests against the residual. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W V : X × Y → ℝ} {ξ : ℝ}
variable {A : Set X} {B : Set Y} {f : X → ℝ} {g : Y → ℝ}

def colMean (ν : Measure Y) (W : X × Y → ℝ) (B : Set Y) (z : X × Y) :=
  across ν W B z.1 / ν.real B

theorem mean_kernel (h : Kernel W) (ν : Measure Y) [IsProbabilityMeasure ν] (B : Set Y) :
    Kernel (colMean ν W B) := by
  refine ⟨((h.across_meas ν B).comp measurable_fst).div measurable_const,fun z => ?_⟩
  have ht := h.across_bounds ν B z.1
  exact ⟨div_nonneg ht.1 measureReal_nonneg,div_le_one_of_le₀ ht.2 measureReal_nonneg⟩

theorem mean_edges (h : Kernel W) (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (B : Set Y) (S : Set X) (T : Set Y) :
    edges μ ν (colMean ν W B) S T = edges μ ν W S B / ν.real B * ν.real T := by
  rw [(mean_kernel h ν B).edge_eval,h.edge_eval]
  simp only [across,colMean,setIntegral_const,smul_eq_mul,integral_const_mul,integral_div]
  ring

def tested (μ : Measure X) (ν : Measure Y) (W : X × Y → ℝ) (A : Set X) (B : Set Y)
    (f : X → ℝ) (g : Y → ℝ) :=
  edges μ ν (fun z => W z * g z.2 * f z.1) A B

theorem pick_rectangle (h : Kernel W) (v : Kernel V) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hf : Test f) (hg : Test g) (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ F : Probe A B, |tested μ ν W A B f g - tested μ ν V A B f g| ≤
      |edges μ ν W F.S F.T - edges μ ν V F.S F.T| := by
  obtain ⟨S,hs,hm,he⟩ := replace_abs (h.rightTest hg) (v.rightTest hg) hA hf μ ν B
  obtain ⟨T,ht,hn,hd⟩ := replace_abs h.flip v.flip hB hg ν μ S
  refine ⟨⟨S,T,hs,ht,hm,hn⟩,he.trans ?_⟩
  rw [edge_flip μ ν W S T,edge_flip μ ν V S T] at hd
  rw [← edge_flip μ ν (fun z => W z * g z.2),← edge_flip μ ν (fun z => V z * g z.2)]
  exact hd

theorem probes_fractional (h : Kernel W) {m n : ℕ} (P : Partition X m) (Q : Partition Y n)
    (hc : familyCut μ ν W P Q ξ) (s : Fin n → Fin m → X → ℝ) (t : Fin n → Fin m → Y → ℝ)
    (hs : ∀ j i, Test (s j i)) (ht : ∀ j i, Test (t j i)) :
    (∑ j, ∑ i, |tested μ ν W (P.cell i) (Q.cell j) (s j i) (t j i) -
      tested μ ν (colMean ν W (Q.cell j)) (P.cell i) (Q.cell j) (s j i) (t j i)|) ≤ ξ := by
  choose F hF using fun j i => pick_rectangle h (mean_kernel h ν (Q.cell j))
    (P.measurable i) (Q.measurable j) (hs j i) (ht j i) μ ν
  refine le_trans ?_ (hc F)
  refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
  rw [Probe.score_eq μ ν h,← mean_edges h μ ν]
  exact hF j i
end Measured
end V2

#print axioms V2.Measured.mean_edges
#print axioms V2.Measured.pick_rectangle
#print axioms V2.Measured.probes_fractional
end
end RegularityTowerHeight
