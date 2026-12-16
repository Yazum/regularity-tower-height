import Papers.RegularityTowerHeight.World
import Papers.RegularityTowerHeight.ProductSites
import Papers.RegularityTowerHeight.ActualRegion

/- v2 §3.5. A finite region of resets on distinct levels and distinct sign coordinates. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open DataSpace
variable {θ a b ε α : ℝ} {H ℓ : ℕ} {J : Type}
    [Fintype J] [DecidableEq J] [NeZero ℓ] [NeZero (siteCount θ)]
    [∀ i, NeZero (widths θ i)]
    (P Q : SplitLaw (uniform (World θ H ℓ J)))
    (g : P.Label → Fin (siteCount θ)) (k : Q.Label → Fin (siteCount θ))
    (W : World θ H ℓ J × World θ H ℓ J → ℝ)
    {U : Fin (siteCount θ) → Fin (siteCount θ) → Prop}
    {I : Type} [Fintype I] (j : I → Fin H) (r : I → J) (D : ResetFamily θ H)

def resetsOn (j : I → Fin H) (r : I → J) (D : ResetFamily θ H) (ε : ℝ)
    (x y : World θ H ℓ J) :=
  regionValue x y (fun i => resetLevel J ℓ D (j i)) r ε

omit [NeZero (siteCount θ)] in
theorem reset_region (hj : Function.Injective j) (hr : Function.Injective r)
    (hd : IsReset a D)
    (hw : ∀ x y, body x → body y → U (site x) (site y) → W (x,y) = resetsOn j r D ε x y)
    (hn : (Fintype.card I:ℝ)*θ^5 ≤ 1)
    (hv : (20*ε)^2 * (Fintype.card I:ℝ) * pulse a ≤ 1/10^6) :
    Region (predict P g (1/10000)) (predict Q k (1/10000))
      (fun i => resetLevel J ℓ D (j i)) U W (fun i => readSign (r i))
      (fun i => dataFlips (r i) Q k (1/10000)) θ 1 (pulse a) 1 ε := by
  refine actual_region P Q g k _ _ r U W hr (fun i => reset_good D hd (j i))
    (fun i => site_one P g _ (j i).succ)
    (fun i => site_one Q k _ (j i).castSucc) ?_ (fun _ _ _ _ => rfl) hw hn (by simpa using hv)
  intro i l hil
  have h := hj.ne hil
  have h₁ : (j i).succ ≠ (j l).succ := by simpa using h
  have h₂ : (j i).castSucc ≠ (j l).castSucc := by simpa using h
  exact ⟨site_two P g _ _ _ h₁,site_two Q k _ _ _ h₂⟩
end V2

#print axioms V2.reset_region
end
end RegularityTowerHeight
