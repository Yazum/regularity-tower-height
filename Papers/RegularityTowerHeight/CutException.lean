import Papers.RegularityTowerHeight.MeasureTable

/- Bound the change in cut integrals due to relabelling a small exceptional set. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype I] [Fintype J] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : X → I} {σ : Y → J} {W V : X × Y → ℝ} {D : I × J → ℝ}
    {A S : Set X} {B T : Set Y} {ξ : ℝ}

theorem nested_edges (h : Kernel W) (hS : MeasurableSet S) (hs : S ⊆ A)
    (hT : MeasurableSet T) (ht : T ⊆ B) :
    edges μ ν W S T ≤ edges μ ν W A B ∧
    edges μ ν W A B - edges μ ν W S T ≤ μ.real A * ν.real B - μ.real S * ν.real T := by
  have he : edges μ ν W (A \ S) B = edges μ ν W A B - edges μ ν W S B := by
    simp_rw [h.edge_eval]
    exact setIntegral_diff hS (h.across_int μ ν B).integrableOn hs
  have he' : edges μ ν W S (B \ T) = edges μ ν W S B - edges μ ν W S T := by
    simp_rw [← edge_flip μ ν W S,h.flip.edge_eval]
    exact setIntegral_diff hT (h.flip.across_int ν μ S).integrableOn ht
  have hx := h.edge_bounds μ ν (A \ S) B
  have hy := h.edge_bounds μ ν S (B \ T)
  rw [he,measureReal_diff hs hS] at hx
  rw [he',measureReal_diff ht hT] at hy
  constructor <;> linarith only [hx,hy]

theorem cut_exception {B : Set X} {C : Set Y} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (h : Kernel W) (k : Kernel V) (he : ∀ x ∉ B, ∀ y ∉ C, W (x,y) = V (x,y)) :
    Close μ ν W V (μ.real B + ν.real C) := by
  intro S T hS hT
  have h1 := nested_edges (μ := μ) (ν := ν) h (hS.diff hB) Set.diff_subset
    (hT.diff hC) Set.diff_subset
  have h2 := nested_edges (μ := μ) (ν := ν) k (hS.diff hB) Set.diff_subset
    (hT.diff hC) Set.diff_subset
  have heq : edges μ ν W (S \ B) (T \ C) = edges μ ν V (S \ B) (T \ C) := by
    apply setIntegral_congr_fun ((hS.diff hB).prod (hT.diff hC))
    exact fun z hz => he z.1 hz.1.2 z.2 hz.2.2
  have hd : μ.real S - μ.real (S \ B) ≤ μ.real B := by
    have hh := measureReal_diff_add_inter (μ := μ) (s := S) hB
    linarith only [hh,measureReal_mono (μ := μ) (Set.inter_subset_right : S ∩ B ⊆ B)]
  have hd' : ν.real T - ν.real (T \ C) ≤ ν.real C := by
    have hh := measureReal_diff_add_inter (μ := ν) (s := T) hC
    linarith only [hh,measureReal_mono (μ := ν) (Set.inter_subset_right : T ∩ C ⊆ C)]
  have h₃ := mul_le_of_le_one_right (sub_nonneg.mpr
    (measureReal_mono (μ := μ) (Set.diff_subset : S \ B ⊆ S))) ((measureReal_mono (μ := ν) (Set.subset_univ T)).trans_eq probReal_univ)
  have h₄ := mul_le_of_le_one_left (sub_nonneg.mpr
    (measureReal_mono (μ := ν) (Set.diff_subset : T \ C ⊆ T))) ((measureReal_mono (μ := μ) (Set.subset_univ (S \ B))).trans_eq probReal_univ)
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
end Measured
end V2

#print axioms V2.Measured.nested_edges
#print axioms V2.Measured.cut_exception
end
end RegularityTowerHeight
