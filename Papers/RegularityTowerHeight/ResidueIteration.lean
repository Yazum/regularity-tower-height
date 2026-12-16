import Papers.RegularityTowerHeight.ResidueBody
import Papers.RegularityTowerHeight.WorldCount
import Papers.RegularityTowerHeight.SwapLaw

/- v2 §3.5. Apply (3.14) in alternating orientations up to the final label. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open DataSpace
variable {θ a b ε : ℝ} {H ℓ m : ℕ}
    [NeZero m] [NeZero ℓ] [NeZero (siteCount θ)] [∀ i, NeZero (widths θ i)]
    (P Q : SplitLaw (uniform (World θ H ℓ (Fin H))))
    (g : P.Label → Fin (siteCount θ)) (k : Q.Label → Fin (siteCount θ))
    (W : World θ H ℓ (Fin H) × World θ H ℓ (Fin H) → ℝ)
    (A : Fin (siteCount θ) → Fin (siteCount θ) → Fin m)
    (D : ResetFamily θ H)

theorem residue_advance (h : ResidueData A D a b ε)
    (hw : ∀ x y, body x → body y → W (x,y) = independentBody A D ε (x,y))
    (hp : (predict P g (1/10000)).siteError ≤ 1/100000)
    (hq : (predict Q k (1/10000)).siteError ≤ 1/100000)
    (hb : P.cost Q W a a ε ≤ b)
    (i : Fin H) (he : carries P Q g k a i.castSucc < 2/3*(1/100)) :
    carries P Q g k a i.succ < 2/3*(1/100) := by
  let c := color (m := m) i
  let j := fun l : Residue H c => l.val
  have hj : Function.Injective j := Subtype.val_injective
  have hc : c.val % 2 = i.val % 2 := color_parity h.even i
  have he' : carries P Q g k a i.castSucc ≤ 2/3*(1/10) := by linarith only [he]
  simp only [carries,Fin.val_castSucc,Fin.val_succ] at he' ⊢
  by_cases ht : i.val % 2 = 0
  · rw [if_pos ht] at he'
    rw [if_neg (by omega : ¬ (i.val+1)%2 = 0)]
    have hb' := (P.cost_transpose Q W a a ε).trans_le hb
    refine reset_advance Q P k g (fun z => W z.swap) j j D h.params hj hj h.tables
      (h.sites c).2 h.density ?_ (h.count c) (h.variance c) hq hb' (here i) he'
    intro x y hx hy hz
    change A (site y) (site x) = c at hz
    change W (y,x) = _
    rw [hw y x hy hx]
    simp only [independentBody,hz,if_neg (by omega : ¬ c.val%2=1)]
    rfl
  rw [if_neg ht] at he'
  rw [if_pos (by omega : (i.val+1)%2 = 0)]
  refine reset_advance P Q g k W j j D h.params hj hj h.tables
    (h.sites c).1 h.density ?_ (h.count c) (h.variance c) hp hb (here i) he'
  intro x y hx hy hz
  change A (site x) (site y) = c at hz
  rw [hw x y hx hy]
  simp only [independentBody,hz,if_pos (by omega : c.val%2=1)]
  rfl

theorem independent_iteration (h : ResidueData A D a b ε)
    (hw : ∀ x y, body x → body y → W (x,y) = independentBody A D ε (x,y))
    (hp : (predict P g (1/10000)).siteError ≤ 1/100000)
    (hq : (predict Q k (1/10000)).siteError ≤ 1/100000)
    (hb : P.cost Q W a a ε ≤ b)
    (he : (predict P g (1/10000)).error (label 0) (10^4*a) < 2/3*(1/100)) :
    cutoff (widths θ H) < P.count ∨ cutoff (widths θ H) < Q.count := by
  have hall (i : Fin (H+1)) : carries P Q g k a i < 2/3*(1/100) := by
    induction i using Fin.induction with
    | zero => exact he
    | succ i ih => exact residue_advance P Q g k W A D h hw hp hq hb i ih
  have hh := hall (Fin.last H)
  unfold carries at hh
  split at hh
  · exact Or.inl (last_count P g h.params.small h.params.size hh.le)
  exact Or.inr (last_count Q k h.params.small h.params.size hh.le)
end V2

#print axioms V2.residue_advance
#print axioms V2.independent_iteration
end
end RegularityTowerHeight
