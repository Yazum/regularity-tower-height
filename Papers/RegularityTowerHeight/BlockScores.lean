import Papers.RegularityTowerHeight.Layout

/- v2 §4.2. Bound the whole block by the bad weight of the one common split law. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open DataSpace
namespace Layout
variable {θ : ℝ} {L V m ℓ : ℕ} (F : Layout θ L V m)

def intensity (θ : ℝ) {L r m : ℕ} : Zone L r m → ℝ
  | .inl _ => ordDensity L r
  | .inr _ => 10^6*θ

set_option maxRecDepth 4096 in
structure Ready : Prop where
  small : Small θ
  test : 10^4*θ ≤ 1/10^6
  length : 0 < L
  budget : ((L:ℝ)*F.D.r) * Real.sqrt θ ≤ 1/10^20
  ordinary : IsOrdinary F.D F.B
  reset : IsReset θ F.R
  sites : ∀ z, SiteBound (siteOrientation F.A z) (intensity θ z) (θ^20)
  count : (V:ℝ)*θ^5 ≤ 1
  variance : (20*θ)^2 * (V:ℝ) * (10^4*θ)^2 ≤ 1/10^6
  reset_count : ∀ c : Fin m, (Fintype.card (Residue V c):ℝ)*θ^5 ≤ 1
  reset_var : ∀ c : Fin m, (20*θ)^2*(Fintype.card (Residue V c):ℝ)*pulse θ ≤ 1/10^6

variable [NeZero ℓ] [NeZero (siteCount θ)] [∀ i, NeZero (widths θ i)]
    (P : SplitLaw (uniform (F.Point ℓ))) (g : P.Label → Fin (siteCount θ))
    (W : F.Point ℓ × F.Point ℓ → ℝ)

def score (b : Fin V) (z : Fin L × Fin F.D.r) :=
  gain (predict P g (1/10000)) (label (slot z.1 b).castSucc)
    (label (slot z.1 b).succ) F.D z.2

def bill (z : Fin L × Fin F.D.r) :=
  let Q := predict P g (1/10000)
  regionCost Q Q (siteOrientation F.A (.inl z)) (badClasses Q Q W θ θ)

omit [NeZero ℓ] [NeZero (siteCount θ)] [∀ i, NeZero (widths θ i)] in
theorem bill_sum (hb : P.cost P W θ θ θ ≤ θ) :
    ∑ z, F.bill P g W z ≤ 9/4*θ := by
  let Q := predict P g (1/10000)
  exact (region_sum W θ θ Q Q univ (fun z => siteOrientation F.A (.inl z))
    (orient_sum F.A (f := fun z => Sum.inl z) (fun _ _ h => Sum.inl.inj h))).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))

theorem score_square (h : F.Ready)
    (hw : ∀ x y, body x → body y → W (x,y) = F.table (x,y))
    (b : Fin V) (z : Fin L × Fin F.D.r) :
    ordDensity L F.D.r * (F.score P g b z)^2/100 ≤ F.bill P g W z + 2*θ^20 := by
  obtain ⟨t,k⟩ := z
  let j := slot (V := V) t
  let r : Fin V → Signals L V F.D.r := fun l => .inl (j l,k)
  have hr : Function.Injective r := by
    intro x y he
    have he' : j x = j y := congrArg Prod.fst (Sum.inl.inj he)
    by_contra hn
    have ha := spaced_slot t x y hn
    change (j x).val+1 < (j y).val ∨ (j y).val+1 < (j x).val at ha
    rw [he'] at ha
    omega
  refine region_square P g W j r F.D F.B k (spaced_slot t) hr h.ordinary
    (fun x y hx hy hz => (hw x y hx hy).trans (F.reads (z := .inl (t,k)) hz)) ?_ ?_ h.small h.test
    (h.sites (.inl (t,k))) b
  · rw [Fintype.card_fin]; exact h.count
  simp only [Fintype.card_fin]
  exact h.variance

end Layout
end V2

#print axioms V2.Layout.bill_sum
#print axioms V2.Layout.score_square
end
end RegularityTowerHeight
