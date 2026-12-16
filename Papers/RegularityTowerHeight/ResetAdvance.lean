import Papers.RegularityTowerHeight.ResetRegion
import Papers.RegularityTowerHeight.ResetStep

/- v2 (3.14) for the actual clipped kernel restricted to a reset region. -/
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

structure ResetParams (θ a b ε : ℝ) : Prop where
  small : Small θ
  size : θ ≤ a
  bad : θ ≤ b
  test : 10^4*a ≤ 1/10^6
  tolerance : 0 < ε
  clip : 20*ε ≤ 1/4

theorem reset_advance (h : ResetParams θ a b ε) (hj : Function.Injective j)
    (hr : Function.Injective r) (hd : IsReset a D)
    (hu : SiteBound U α (θ^20)) (hα : 10^6*b ≤ α)
    (hw : ∀ x y, body x → body y → U (site x) (site y) → W (x,y) = resetsOn j r D ε x y)
    (hn : (Fintype.card I:ℝ)*θ^5 ≤ 1)
    (hv : (20*ε)^2 * (Fintype.card I:ℝ) * pulse a ≤ 1/10^6)
    (hp : (predict P g (1/10000)).siteError ≤ 1/100000)
    (hb : P.cost Q W a a ε ≤ b) (i : I)
    (he : (predict Q k (1/10000)).error (label (j i).castSucc) (10^4*a) ≤ 2/3*(1/10)) :
    (predict P g (1/10000)).error (label (j i).succ) (10^4*a) < 2/3*(1/100) := by
  have H₀ := reset_region P Q g k W j r D hj hr hd hw hn hv
  have hs := reset_scale h.small h.size h.test h.tolerance h.clip
  have hm : event (uniform (World θ H ℓ J)) body = 2/3 := body_mass
  have hi : a ≤ (predict P g (1/10000)).threshold := by
    change a ≤ 1/10000
    linarith only [h.test]
  have H₁ := H₀.detects_level i hs hi (equal_sites P g _) (equal_sites Q k _) hm hu
  have hc := (region_le W a ε (predict P g (1/10000)) (predict Q k (1/10000)) U).trans
    (mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 9/4 by norm_num))
  exact reset_step (label (j i).succ) (label (j i).castSucc) (D (j i)) h.small h.size h.bad
    h.test hα rfl hp hm H₁ hc he
end V2

#print axioms V2.reset_advance
end
end RegularityTowerHeight
