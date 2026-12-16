import Papers.RegularityTowerHeight.Reset

/- §3.4. Site masses and the proportions uncovered by the previous lists. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X J : Type*} [Fintype X] [Fintype J] {μ : X → ℝ} {s : ℕ}

def siteMass (s : ℕ) : ℝ := (2/3)/(s:ℝ)
theorem site_mass_pos (hs : 0 < s) : 0 < siteMass s := by unfold siteMass; positivity
theorem site_mass_total (hs : 0 < s) : siteMass s*s = (2:ℝ)/3 :=
  div_mul_cancel₀ _ (by exact_mod_cast hs.ne')

namespace SitePrediction
variable (P : SitePrediction μ (Fin s)) (L : X → J) (τ : ℝ)

def atSite (j : Fin s) (x : X) := P.body x ∧ P.site x = j
def equalSites := ∀ j, event μ (P.atSite j) = siteMass s
def within (A : Finset (Fin s)) (x : X) := P.body x ∧ P.site x ∈ A

theorem within_mass (h : P.equalSites) (A : Finset (Fin s)) :
    event μ (P.within A) = A.card * siteMass s := by
  have he := event_labels μ P.body P.site A
  change (∑ j ∈ A, event μ (P.atSite j)) = event μ (P.within A) at he
  rw [← he]
  simp only [h _,sum_const,nsmul_eq_mul]

theorem missed_bound (N : X → Prop) :
    0 ≤ P.missedAt L τ N ∧ P.missedAt L τ N ≤ event μ N := by
  rw [← P.part.event_avg N]
  exact ⟨sum_nonneg fun i _ => mul_nonneg (P.part.prior.pos _)
    ((P.part.conditional i).event_bounds _).1,
    P.part.prior.mono fun i => (P.part.conditional i).event_mono fun _ h => h.1⟩

theorem missed_within (A : Finset (Fin s)) :
    (∑ j ∈ A, P.missedAt L τ (P.atSite j)) = P.missedAt L τ (P.within A) := by
  unfold missedAt volume
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  have he := event_labels (P.part.post i) (fun x => P.body x ∧ P.missed L τ i x) P.site A
  simpa only [atSite,within,and_right_comm]
    using congrArg (P.part.weight i * ·) he

theorem missed_total :
    (∑ j, P.missedAt L τ (P.atSite j)) = P.error L τ := by
  rw [P.missed_within]
  have he (i) : (fun x => P.within univ x ∧ P.missed L τ i x) = P.missed L τ i :=
    funext fun x => propext ⟨fun hx => hx.2,fun hx => ⟨⟨hx.1,mem_univ _⟩,hx⟩⟩
  unfold missedAt error
  simp_rw [he]

def fraction (j : Fin s) := P.missedAt L τ (P.atSite j) / siteMass s

theorem fraction_bounds (hs : 0 < s) (h : P.equalSites) :
    Bounded (P.fraction L τ) := by
  intro j
  obtain ⟨h0,h1⟩ := P.missed_bound L τ (P.atSite j)
  exact ⟨div_nonneg h0 (site_mass_pos hs).le,(div_le_one (site_mass_pos hs)).mpr
    (h1.trans_eq (h j))⟩

theorem fraction_total (hs : 0 < s) (he : P.error L τ ≤ 1/1500) :
    (∑ j, P.fraction L τ j) ≤ (s:ℝ)/1000 := by
  unfold fraction
  rw [← sum_div,P.missed_total,div_le_iff₀ (site_mass_pos hs)]
  linarith only [site_mass_total hs,he]

end SitePrediction

#print axioms SitePrediction.within_mass
#print axioms SitePrediction.missed_total
#print axioms SitePrediction.fraction_total
end
end RegularityTowerHeight
