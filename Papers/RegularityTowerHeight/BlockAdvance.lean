import Papers.RegularityTowerHeight.BlockScores

/- v2 §4.2. From the entry to the ordinary block and past the reset. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open DataSpace
namespace Layout
variable {θ : ℝ} {L V m ℓ : ℕ} (F : Layout θ L V m)
variable [NeZero ℓ] [NeZero (siteCount θ)] [∀ i, NeZero (widths θ i)]
    (P : SplitLaw (uniform (F.Point ℓ))) (g : P.Label → Fin (siteCount θ))
    (W : F.Point ℓ × F.Point ℓ → ℝ)

def err (i : Fin (V*(L+1)+1)) := (predict P g (1/10000)).error (label i) (10^4*θ)

theorem advance (h : F.Ready)
    (hw : ∀ x y, body x → body y → W (x,y) = F.table (x,y))
    (hb : P.cost P W θ θ θ ≤ θ)
    (b : Fin V) (he : F.err P g (boundary L b.castSucc) < 2/3*(1/100)) :
    F.err P g (turn L b).castSucc ≤ 2/3*(1/10) := by
  let e := fun i => F.err P g (position L b i)
  have hg (t : Fin L) : 3/2*(e (t.val+1)-e t.val) ≤
      charge * (∑ k, F.score P g b (t,k)) + 3/2*(charge^2*(10^4*θ)) := by
    unfold e
    rw [after_slot,before_slot]
    exact error_increment (predict P g (1/10000)) (label (slot t b).castSucc)
      (label (slot t b).succ) F.D
  have hx := block_increase e (F.score P g b) (F.bill P g W) h.length F.D.count
    h.small h.budget hg (F.score_square P g W h hw b) (F.bill_sum P g W hb)
  unfold e at hx
  rw [start_position,final_position] at hx
  linarith only [he,hx]

theorem restart [NeZero m] (h : F.Ready)
    (hw : ∀ x y, body x → body y → W (x,y) = F.table (x,y))
    (hb : P.cost P W θ θ θ ≤ θ) (hp : (predict P g (1/10000)).siteError ≤ 1/100000)
    (b : Fin V) (he : F.err P g (turn L b).castSucc ≤ 2/3*(1/10)) :
    F.err P g (boundary L b.succ) < 2/3*(1/100) := by
  let c := color (m := m) b
  let j := fun l : Residue V c => turn L l.val
  let r := fun l : Residue V c => (Sum.inr (j l) : Signals L V F.D.r)
  have hj : Function.Injective j := (turn_inj L).comp Subtype.val_injective
  have hr : Function.Injective r := fun _ _ he => hj (Sum.inr.inj he)
  have par : ResetParams θ θ θ θ := ⟨h.small,le_rfl,le_rfl,h.test,h.small.pos,
    by linarith only [h.test]⟩
  rw [← next_position]
  exact reset_advance P P g g W j r F.R par hj hr h.reset
    (h.sites (.inr c)) le_rfl (fun x y hx hy hz => (hw x y hx hy).trans (F.reads (z := .inr c) hz))
    (h.reset_count c) (h.reset_var c) hp hb (here b) he

end Layout
end V2

#print axioms V2.Layout.advance
#print axioms V2.Layout.restart
end
end RegularityTowerHeight
