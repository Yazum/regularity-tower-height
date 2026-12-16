import Papers.RegularityTowerHeight.ShortLists

/- §3.1, eq:start. Charge the prediction error, invalid slices and light labels separately. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X Z J : Type*} [Fintype X] [Fintype J] {μ : X → ℝ}

namespace SitePrediction
variable (P : SitePrediction μ Z) (L : X → J) {τ : ℝ}

theorem invalid_charge (hi : 0 ≤ P.threshold) (i : P.part.Label) :
    event (P.part.post i) (fun x => P.slice i x ∧ ¬P.valid i) ≤ P.threshold := by
  by_cases h : P.valid i
  · simpa [event,volume,flag,h] using hi
  exact ((P.part.conditional i).event_mono (fun _ h => h.1)).trans
    (le_of_not_ge (show ¬P.threshold ≤ event (P.part.post i) (P.slice i) from h))


theorem error_bound (hi : 0 ≤ P.threshold)
    (F G : P.part.Label → X → Prop)
    (h : ∀ i x, P.missed L τ i x →
      F i x ∨ (P.slice i x ∧ ¬ P.valid i) ∨ G i x) :
    P.error L τ ≤ volume P.part.weight (fun i => event (P.part.post i) (F i)) + P.threshold +
      volume P.part.weight (fun i => event (P.part.post i) (G i)) := by
  rw [add_assoc,← P.part.prior.const P.threshold,← vol_add,← vol_add]
  refine P.part.prior.mono fun i => ?_
  have he := (P.part.conditional i).event_union (E := P.missed L τ i)
    (F := F i) (G := fun x => (P.slice i x ∧ ¬P.valid i) ∨ G i x) (h i)
  have hv := (P.part.conditional i).event_union
    (E := fun x => (P.slice i x ∧ ¬P.valid i) ∨ G i x)
    (F := fun x => P.slice i x ∧ ¬P.valid i) (G := G i) (fun _ hx => hx)
  exact he.trans (add_le_add le_rfl (hv.trans (add_le_add (P.invalid_charge hi i) le_rfl)))

def unlisted (τ : ℝ) (i : P.part.Label) (x : X) :=
  P.core i x ∧ L x ∉ P.shortlist L τ i

theorem split_error (hi : 0 ≤ P.threshold) :
    P.error L τ ≤ P.siteError + P.threshold +
      volume P.part.weight (fun i => event (P.part.post i) (P.unlisted L τ i)) := by
  refine P.error_bound L hi (fun i x => P.body x ∧ P.site x ≠ P.guess i) _ ?_
  intro i x hx
  by_cases h : P.site x = P.guess i
  · by_cases hv : P.valid i
    · exact Or.inr (Or.inr ⟨⟨hv,hx.1,h⟩,fun h' => hx.2 ⟨⟨hv,hx.1,h⟩,h'⟩⟩)
    exact Or.inr (Or.inl ⟨⟨hx.1,h⟩,hv⟩)
  exact Or.inl ⟨hx.1,h⟩

theorem start_error (hi : 0 ≤ P.threshold) (ht : 0 ≤ τ) (e : P.part.Label → J) :
    P.error L τ ≤ volume P.part.weight (fun i => event (P.part.post i)
      (fun x => P.body x ∧ (P.site x,L x) ≠ (P.guess i,e i))) + P.threshold + τ := by
  let G := fun i x => P.unlisted L τ i x ∧ L x = e i
  have hg (i) : event (P.part.post i) (G i) ≤ τ := by
    by_cases h : e i ∈ P.shortlist L τ i
    · have hz : ∀ x, ¬ G i x := fun x hx => hx.1.2 (hx.2.symm ▸ h)
      simpa [event,volume,flag,hz] using ht
    have hh : ¬τ ≤ P.load L i (e i) := fun hh => h (mem_filter.mpr ⟨mem_univ _,hh⟩)
    exact ((P.part.conditional i).event_mono
      (F := fun x => P.core i x ∧ L x = e i) (fun _ hx => ⟨hx.1.1,hx.2⟩)).trans (le_of_not_ge hh)
  refine le_trans (P.error_bound L hi _ G ?_) (add_le_add le_rfl
    ((P.part.prior.mono hg).trans_eq (P.part.prior.const τ)))
  intro i x hx
  by_cases h : (P.site x,L x) = (P.guess i,e i)
  · obtain ⟨hs,he⟩ := Prod.mk.inj h
    by_cases hv : P.valid i
    · exact Or.inr (Or.inr ⟨⟨⟨hv,hx.1,hs⟩,fun h' => hx.2 ⟨⟨hv,hx.1,hs⟩,h'⟩⟩,he⟩)
    exact Or.inr (Or.inl ⟨⟨hx.1,hs⟩,hv⟩)
  exact Or.inl ⟨hx.1,h⟩

end SitePrediction

#print axioms SitePrediction.split_error
#print axioms SitePrediction.start_error
end
end RegularityTowerHeight
