import Papers.RegularityTowerHeight.FractionalCut
import Papers.RegularityTowerHeight.IndicatorTest

/- v2 §2.1. The family of simultaneous rectangle constraints equals the sum of the fractional cut suprema. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
theorem independent_sups {L : Type*} [Fintype L] {S : L → Set ℝ} {c : ℝ}
    (hn : ∀ i, (S i).Nonempty)
    (h : ∀ x : L → ℝ, (∀ i, x i ∈ S i) → ∑ i, x i ≤ c) :
    ∑ i, sSup (S i) ≤ c := by
  by_contra! hh
  let u := ∑ i, sSup (S i)
  let ε := (u - c) / ((Fintype.card L:ℝ)+1)
  have he : 0 < ε := div_pos (sub_pos.mpr hh) (by positivity)
  choose x hx h' using fun i => exists_lt_of_lt_csSup (hn i)
    (sub_lt_self (sSup (S i)) he)
  have hs := sum_le_sum (s := univ) fun i _ => (h' i).le
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hs
  have hi : ε * ((Fintype.card L:ℝ)+1) = u - c := div_mul_cancel₀ _ (by positivity)
  unfold u at hi
  linarith only [hs,h x hx,he,hi]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W V : X × Y → ℝ} {ξ : ℝ}
variable {A : Set X} {B : Set Y} {f : X → ℝ} {g : Y → ℝ}
variable {m n : ℕ}

def values (μ : Measure X) (ν : Measure Y) (W : X × Y → ℝ) (A : Set X) (B : Set Y) :=
  {z : ℝ | ∃ f g, Test f ∧ Test g ∧
    |tested μ ν W A B f g - tested μ ν (colMean ν W B) A B f g| = z}

theorem values_bounded (h : Kernel W) (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Set X) (B : Set Y) :
    (values μ ν W A B).Nonempty ∧ BddAbove (values μ ν W A B) := by
  constructor
  · exact ⟨_,fun _ => 0,fun _ => 0,⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩,
      ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩,rfl⟩
  refine ⟨μ.real A * ν.real B,?_⟩
  rintro _ ⟨f,g,hf,hg,rfl⟩
  have hu := ((h.rightTest hg).leftTest hf).edge_bounds μ ν A B
  have hv := (((mean_kernel h ν B).rightTest hg).leftTest hf).edge_bounds μ ν A B
  exact abs_le.mpr ⟨by unfold tested;linarith only [hu,hv],by unfold tested;linarith only [hu,hv]⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem indicator_edges (W : X × Y → ℝ) (F : Probe A B) :
    tested μ ν W A B (F.S.indicator (fun _ => 1)) (F.T.indicator (fun _ => 1)) =
      edges μ ν W F.S F.T := by
  have he : (fun z => W z * F.T.indicator (fun _ => (1:ℝ)) z.2 *
      F.S.indicator (fun _ => (1:ℝ)) z.1) = (F.S ×ˢ F.T).indicator W := by
    funext z
    by_cases h₁ : z.1 ∈ F.S <;> by_cases h₂ : z.2 ∈ F.T <;> simp [Set.indicator,h₁,h₂]
  rw [tested,he,edges,setIntegral_indicator (F.sm.prod F.tm),
    Set.inter_eq_self_of_subset_right (Set.prod_mono F.left F.right)]
  rfl

theorem cut_iff (h : Kernel W) (P : Partition X m) (Q : Partition Y n) :
    familyCut μ ν W P Q ξ ↔
      (∑ j, ∑ i, sSup (values μ ν W (P.cell i) (Q.cell j))) ≤ ξ := by
  constructor
  · intro hc
    let S := fun z : Fin n × Fin m => values μ ν W (P.cell z.2) (Q.cell z.1)
    have hb z : (S z).Nonempty ∧ BddAbove (S z) := values_bounded h μ ν _ _
    rw [← Fintype.sum_prod_type' (fun j i => sSup (values μ ν W (P.cell i) (Q.cell j)))]
    refine independent_sups (S := S) (fun z => (hb z).1) ?_
    intro x hx
    change ∀ z, ∃ f g, Test f ∧ Test g ∧
      |tested μ ν W (P.cell z.2) (Q.cell z.1) f g -
        tested μ ν (colMean ν W (Q.cell z.1)) (P.cell z.2) (Q.cell z.1) f g| = x z at hx
    choose s t hs ht he using hx
    rw [Fintype.sum_prod_type]
    simp_rw [← he]
    exact probes_fractional h P Q hc (fun j i => s (j,i)) (fun j i => t (j,i))
      (fun j i => hs _) (fun j i => ht _)
  · intro hc F
    refine le_trans ?_ hc
    refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
    let G := F j i
    refine le_csSup (values_bounded h μ ν _ _).2
      ⟨_,_,(indicator_test G.sm G.left μ).1,(indicator_test G.tm G.right ν).1,?_⟩
    rw [indicator_edges W G,indicator_edges _ G,mean_edges h,Probe.score_eq μ ν h]
end Measured
end V2

#print axioms V2.Measured.independent_sups
#print axioms V2.Measured.cut_iff
end
end RegularityTowerHeight
