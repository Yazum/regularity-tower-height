import Papers.RegularityTowerHeight.ShortLists

/- §3.3. Charge every tested coordinate directly to its listed mass, inside the active sites. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace SitePrediction
variable {Y Z J : Type*} [Fintype Y] [Fintype J] {ν : Y → ℝ}
    (Q : SitePrediction ν Z) (L : Y → J) {τ c : ℝ}
    {N : Y → Prop}

def SiteUnion (Q : SitePrediction ν Z) (N : Y → Prop) :=
  ∀ y y', N y → Q.body y' → Q.site y' = Q.site y → N y'

theorem covered_cost (i : Q.part.Label) (hN : Q.SiteUnion N)
    (E : J → Y → Prop) (hc : 0 ≤ c)
    (he : ∀ k, event (Q.part.post i) (E k) ≤ c*τ) :
    event (Q.part.post i) (fun y => N y ∧ Q.covered L τ i y ∧ E (L y) y) ≤
      c * event (Q.part.post i) N := by
  let F := fun y => N y ∧ Q.covered L τ i y ∧ E (L y) y
  change event (Q.part.post i) F ≤ _
  rw [← event_by_label (Q.part.post i) F L,← event_by_label (Q.part.post i) N L,mul_sum]
  refine sum_le_sum fun k _ => ?_
  by_cases h : ∃ y, F y ∧ L y = k
  · obtain ⟨y,⟨hy,⟨hcore,hlist⟩,_⟩,hy'⟩ := h
    subst k
    have hm : τ ≤ Q.load L i (L y) := (mem_filter.mp hlist).2
    have hl : Q.load L i (L y) ≤ event (Q.part.post i) (fun w => N w ∧ L w = L y) :=
      (Q.part.conditional i).event_mono fun w hw =>
        ⟨hN y w hy hw.1.2.1 (hw.1.2.2.trans hcore.2.2.symm),hw.2⟩
    refine le_trans ((Q.part.conditional i).event_mono (F := E (L y)) ?_)
      ((he _).trans (mul_le_mul_of_nonneg_left (hm.trans hl) hc))
    intro w hw
    rw [← hw.2]
    exact hw.1.2.2
  have hz : event (Q.part.post i) (fun y => F y ∧ L y = k) = 0 := by
    have hv (y : Y) : ¬(F y ∧ L y = k) := fun h' => h ⟨y,h'⟩
    simp [event,volume,flag,hv]
  rw [hz]
  exact mul_nonneg hc ((Q.part.conditional i).event_bounds _).1

end SitePrediction

#print axioms SitePrediction.covered_cost
end
end RegularityTowerHeight
