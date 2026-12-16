import Papers.RegularityTowerHeight.Study
import Papers.RegularityTowerHeight.SelectorMarginal

/- v2 §3.4. Integrate over the rows first, leaving the column selector outside the site sums. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y T V H K : Type*} [Fintype X] [Fintype Y]
    {s : ℕ} {μ : X → ℝ} {ν : Y → ℝ}
    {P : SitePrediction μ (Fin s)} {Q : SitePrediction ν (Fin s)}
    (A : Selection P) (B : Selection Q) (U : Fin s → Fin s → Prop)

variable (F : P.part.Label → X → Y → ℝ)

def atRowSite (Q : SitePrediction ν (Fin s)) (z : Fin s) (y : Y) :=
  volume A.selected (fun u => flag (P.guess u.1 = z) *
    (flag (U (P.guess u.1) (Q.site y)) * F u.1 u.2 y))

theorem sum_row_sites (Q : SitePrediction ν (Fin s)) (y : Y) :
    (∑ z, atRowSite A U F Q z y) =
      volume A.selected (fun u => flag (U (P.guess u.1) (Q.site y)) * F u.1 u.2 y) := by
  simp [atRowSite,← vol_sum,flag]

theorem study_sites :
    study A B U (fun i _ => F i) =
      volume B.marginal (fun y => ∑ z, atRowSite A U F Q z y) := by
  rw [study,vol_product,vol_comm A.selected,← B.forget]
  refine sum_congr rfl ?_
  rintro ⟨j,y⟩ _
  by_cases h : B.selected (j,y) = 0
  · simp [h]
  simp only [sum_row_sites,(B.selected_support h).2.2]

theorem atRowSite_bound (Q : SitePrediction ν (Fin s)) (h : P.equalSites)
    (hb : ∀ i x y, U (P.guess i) (Q.site y) → A.atom i x ≠ 0 → |F i x y| ≤ 1)
    (z : Fin s) (y : Y) : |atRowSite A U F Q z y| ≤ 1/(s:ℝ) := by
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (A.guess_mass h z))
  refine sum_le_sum ?_
  rintro ⟨i,x⟩ _
  by_cases hx : A.atom i x = 0
  · simp [Selection.selected,hx]
  have h₁ := A.selected_pos (i,x)
  by_cases hu : U (P.guess i) (Q.site y)
  · simp only [abs_mul,abs_of_nonneg h₁,abs_of_nonneg (flag_bounds _).1]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (flag_bounds _).1
        (mul_le_one₀ (flag_bounds _).2 (abs_nonneg _) (hb i x y hu hx))) h₁
  simp only [show flag (U (P.guess i) (Q.site y)) = 0 by simp [flag,hu],
    zero_mul,mul_zero,abs_zero]
  exact mul_nonneg h₁ (flag_bounds _).1

theorem atRowSite_equal (Q : SitePrediction ν (Fin s)) {G : P.part.Label → X → Y → ℝ}
    (z : Fin s) (y : Y) (he : ∀ i x, A.atom i x ≠ 0 → P.guess i = z →
      U (P.guess i) (Q.site y) → F i x y = G i x y) :
    atRowSite A U F Q z y = atRowSite A U G Q z y := by
  refine sum_congr rfl ?_
  rintro ⟨i,x⟩ _
  by_cases hx : A.atom i x = 0
  · simp [Selection.selected,hx]
  by_cases hz : P.guess i = z
  · by_cases hu : U (P.guess i) (Q.site y)
    · simp only [he i x hx hz hu]
    simp [flag,hu]
  simp [flag,hz]
end V2

#print axioms V2.study_sites
#print axioms V2.atRowSite_bound
#print axioms V2.atRowSite_equal
end
end RegularityTowerHeight
