import Papers.RegularityTowerHeight.OrdinaryFamily
import Papers.RegularityTowerHeight.ResetRegion

/- v2 §4.1. Apply the two-copy and sign estimates to repeated uses of one position and scale. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open DataSpace
variable {θ α : ℝ} {H ℓ : ℕ} {J : Type}
    [Fintype J] [DecidableEq J] [NeZero ℓ] [NeZero (siteCount θ)]
    [∀ i, NeZero (widths θ i)]
    (P : SplitLaw (uniform (World θ H ℓ J)))
    (g : P.Label → Fin (siteCount θ))
    (W : World θ H ℓ J × World θ H ℓ J → ℝ)
    {U : Fin (siteCount θ) → Fin (siteCount θ) → Prop}
    {I : Type} [Fintype I] (j : I → Fin H) (r : I → J)
    (D : Scales (10^4*θ)) (B : OrdinaryFamily θ H D.r) (k : Fin D.r)

def Spaced (j : I → Fin H) : Prop :=
  ∀ i l, i ≠ l → (j i).val+1 < (j l).val ∨ (j l).val+1 < (j i).val

def ordinaryOn (x y : World θ H ℓ J) :=
  regionValue x y (fun i => ordinaryLevel J ℓ B (j i) k) r θ

omit [NeZero (siteCount θ)] in
theorem ordinary_region (hj : Spaced j) (hr : Function.Injective r)
    (hd : IsOrdinary D B)
    (hw : ∀ x y, body x → body y → U (site x) (site y) → W (x,y) = ordinaryOn j r D B k x y)
    (hn : (Fintype.card I:ℝ)*θ^5 ≤ 1)
    (hv : (20*θ)^2 * (Fintype.card I:ℝ) * (10^4*θ)^2 ≤ 1/10^6) :
    Region (predict P g (1/10000)) (predict P g (1/10000))
      (fun i => ordinaryLevel J ℓ B (j i) k) U W (fun i => readSign (r i))
      (fun i => dataFlips (r i) P g (1/10000)) θ (D.q k) (D.prob k) (D.prob k) θ := by
  have hs₁ (i : I) : (j i).castSucc.val = (j i).val := rfl
  have hs₂ (i : I) : (j i).succ.val = (j i).val+1 := rfl
  have h (i) := site_two P g (1/10000) (j i).castSucc (j i).succ
    (by have := hs₁ i; have := hs₂ i; omega)
  refine actual_region P P g g _ _ r U W hr (fun i => ordinary_good D B hd (j i) k)
    h h ?_ (fun _ _ _ _ => rfl) hw hn (by rw [D.weight]; exact hv)
  intro i l hil
  have hs := hj i l hil
  have h₁ := hs₁ i
  have h₂ := hs₂ i
  have h₃ := hs₁ l
  have h₅ := hs₂ l
  have h₄ := site_four P g (1/10000) (j i).castSucc (j i).succ (j l).castSucc (j l).succ
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨h₄,h₄⟩

theorem region_square (hj : Spaced j) (hr : Function.Injective r)
    (hd : IsOrdinary D B)
    (hw : ∀ x y, body x → body y → U (site x) (site y) → W (x,y) = ordinaryOn j r D B k x y)
    (hn : (Fintype.card I:ℝ)*θ^5 ≤ 1)
    (hv : (20*θ)^2 * (Fintype.card I:ℝ) * (10^4*θ)^2 ≤ 1/10^6)
    (ht : Small θ) (hm : 10^4*θ ≤ 1/10^6) (hu : SiteBound U α (θ^20)) (i : I) :
    let Q := predict P g (1/10000)
    α * (gain Q (label (j i).castSucc) (label (j i).succ) D k)^2 / 100 ≤
      regionCost Q Q U (badClasses Q Q W θ θ) + 2*θ^20 := by
  let Q := predict P g (1/10000)
  have he := ordinary_region P g W j r D B k hj hr hd hw hn hv
  have hi : θ ≤ Q.threshold := by change θ ≤ 1/10000;linarith only [hm]
  have hs := he.detects_level i (ordinary_scale D k ht hm) hi
    (equal_sites P g _) (equal_sites P g _) body_mass hu
  exact ordinary_square Q (label (j i).castSucc) (label (j i).succ) D k (B (j i) k) hm rfl hs
end V2

#print axioms V2.ordinary_region
#print axioms V2.region_square
end
end RegularityTowerHeight
