import Papers.RegularityTowerHeight.SelectorMarginal
import Papers.RegularityTowerHeight.Study
import Papers.RegularityTowerHeight.SiteMix

/- v2 (3.7). Pass the site cut norm estimate to arbitrary fractional selections. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y T V H K : Type*} [Fintype X] [Fintype Y]
    {s : ℕ} {μ : X → ℝ} {ν : Y → ℝ}
    {P : SitePrediction μ (Fin s)} {Q : SitePrediction ν (Fin s)}
    (A : Selection P) (B : Selection Q) (U : Fin s → Fin s → Prop)


def siteLoad (A : Selection P) (z : Fin s) :=
  (s:ℝ) * imageMass A.selected (Selection.atGuess P) z

theorem load_bound (hp : P.equalSites) : Bounded (siteLoad A) := by
  intro z
  have he : siteLoad A z = (s:ℝ)*event A.selected (fun u => P.guess u.1 = z) := by
    simp [siteLoad,event,volume,Selection.atGuess,flag,imageMass]
    left
    exact sum_congr rfl fun x _ => by by_cases h : P.guess x.1 = z <;> simp [h]
  rw [he]
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg fun u _ => mul_nonneg (A.selected_pos u) (flag_bounds _).1)
  have hs : (0:ℝ) < s := by exact_mod_cast Fin.pos z
  linarith only [(le_div_iff₀ hs).mp (A.guess_mass hp z)]

theorem site_rectangle (F : Fin s → Fin s → ℝ) :
    rect univ univ F (siteLoad A) (siteLoad B) =
      (s:ℝ)^2 * volume (tensor A.selected B.selected) (fun z => F (P.guess z.1.1) (Q.guess z.2.1)) := by
  change _ = (s:ℝ)^2 * volume (tensor A.selected B.selected)
    (fun z => F (Selection.atGuess P z.1) (Selection.atGuess Q z.2))
  rw [← volume_image₂ A.selected B.selected (Selection.atGuess P) (Selection.atGuess Q)
    (fun z => F z.1 z.2)]
  simp only [rect,siteLoad,volume,tensor,Fintype.sum_prod_type,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem selected_mix_cut [NeZero s] {α ξ : ℝ} (hu : ∀ C F : Finset (Fin s),
      |∑ z ∈ C, ∑ t ∈ F, (flag (U z t) - α)| ≤ ξ * (s:ℝ)^2)
    (hp : P.equalSites) (hq : Q.equalSites) :
    α*A.total*B.total - ξ ≤ selectedMass A B U := by
  have h := close_of_rectangles (D := fun i j => flag (U i j)) (E := fun _ _ => α)
    hu univ univ _ _ (fun z _ => load_bound A hp z) (fun z _ => load_bound B hq z)
  rw [site_rectangle,site_rectangle] at h
  have hh : volume (tensor A.selected B.selected) (fun _ => α) = α*A.total*B.total := by
    rw [vol_product]
    simp only [volume,Selection.total,← sum_mul]
    ring
  rw [hh] at h
  have hs : (0:ℝ) < s := by exact_mod_cast NeZero.pos s
  apply le_of_mul_le_mul_left _ (pow_pos hs 2)
  simp only [selectedMass,study,mul_one]
  linarith only [(abs_le.mp h).1]
theorem selected_mix [NeZero s] {α ξ : ℝ} (hu : SiteBound U α ξ)
    (hp : P.equalSites) (hq : Q.equalSites) :
    α*A.total*B.total - ξ ≤ selectedMass A B U :=
  selected_mix_cut A B U hu.rect hp hq

end V2

#print axioms V2.load_bound
#print axioms V2.site_rectangle
#print axioms V2.selected_mix_cut
#print axioms V2.selected_mix
end
end RegularityTowerHeight
