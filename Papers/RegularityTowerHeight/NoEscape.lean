import Papers.RegularityTowerHeight.FiniteEvents

/- §3.3. Account for both columns under a transformation of the active set. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {Y : Type*} [Fintype Y] {ν : Y → ℝ} {N : Y → Prop}

def PreservesOn (ν : Y → ℝ) (N : Y → Prop) (rev : Y → Y) :=
  ∀ U : Y → Prop, event ν (fun y => N y ∧ U (rev y)) = event ν (fun y => N y ∧ U y)

theorem no_escape (hn : Law ν) (hp : 0 < event ν N) {rev : Y → Y}
    (hrev : PreservesOn ν N rev) (bad noise dev : Y → Prop)
    (hb : event ν bad ≤ (1/200)* event ν N)
    (hz : event ν noise ≤ (1/100)* event ν N)
    (hd : event ν (fun y => N y ∧ dev y) ≤ (4/125)*event ν N)
    (h : ∀ y, N y → bad y ∨ noise y ∨ dev y ∨ dev (rev y)) : False := by
  have hs : event ν N ≤ event ν bad + (event ν noise +
      (event ν (fun y => N y ∧ dev y) + event ν (fun y => N y ∧ dev (rev y)))) := by
    let U := fun y => (N y ∧ dev y) ∨ (N y ∧ dev (rev y))
    have hu := hn.event_union (E := U) (F := fun y => N y ∧ dev y)
      (G := fun y => N y ∧ dev (rev y)) (fun _ h => h)
    refine le_trans (hn.event_union (F := bad) (G := fun y => noise y ∨ U y) ?_)
      (add_le_add le_rfl ((hn.event_union (F := noise) (G := U)
        (fun _ h => h)).trans (add_le_add le_rfl hu)))
    intro y hy
    rcases h y hy with hb' | hz' | h' | h'
    · exact .inl hb'
    · exact .inr (.inl hz')
    · exact .inr (.inr (.inl ⟨hy,h'⟩))
    · exact .inr (.inr (.inr ⟨hy,h'⟩))
  rw [hrev dev] at hs
  linarith only [hp,hs,hb,hz,hd]

#print axioms no_escape
end
end RegularityTowerHeight
