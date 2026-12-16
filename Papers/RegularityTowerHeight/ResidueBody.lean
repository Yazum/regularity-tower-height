import Papers.RegularityTowerHeight.ResetAdvance
import Papers.RegularityTowerHeight.Residue

/- v2 §3.5. The region of a site pair uses one orientation for all its levels. -/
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

def residueValue (D : ResetFamily θ H) (ε : ℝ) (c : Fin m)
    (x y : World θ H ℓ (Fin H)) :=
  resetsOn (I := Residue H c) Subtype.val Subtype.val D ε x y

def independentBody (A : Fin (siteCount θ) → Fin (siteCount θ) → Fin m)
    (D : ResetFamily θ H) (ε : ℝ) (z : World θ H ℓ (Fin H) × World θ H ℓ (Fin H)) :=
  let c := A (site z.1) (site z.2)
  if c.val % 2 = 1 then residueValue D ε c z.1 z.2 else residueValue D ε c z.2 z.1

omit [NeZero m] [NeZero ℓ] [NeZero (siteCount θ)] in
theorem independent_bounded :
    Bounded (independentBody (ℓ := ℓ) A D ε) := by
  have hc (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  intro z
  simp only [independentBody]
  split <;> exact hc _

structure ResidueData (A : Fin (siteCount θ) → Fin (siteCount θ) → Fin m)
    (D : ResetFamily θ H) (a b ε : ℝ) : Prop where
  params : ResetParams θ a b ε
  even : 2 ∣ m
  density : 10^6*b ≤ (m:ℝ)⁻¹
  sites : ∀ c, SiteBound (fun z t => A z t = c) (m:ℝ)⁻¹ (θ^20) ∧
    SiteBound (fun z t => A t z = c) (m:ℝ)⁻¹ (θ^20)
  tables : IsReset a D
  count : ∀ c : Fin m, (Fintype.card (Residue H c):ℝ)*θ^5 ≤ 1
  variance : ∀ c : Fin m, (20*ε)^2*(Fintype.card (Residue H c):ℝ)*pulse a ≤ 1/10^6

def carries (P Q : SplitLaw (uniform (World θ H ℓ (Fin H))))
    (g : P.Label → Fin (siteCount θ)) (k : Q.Label → Fin (siteCount θ))
    (a : ℝ) (i : Fin (H+1)) :=
  if i.val % 2 = 0 then (predict P g (1/10000)).error (label i) (10^4*a)
  else (predict Q k (1/10000)).error (label i) (10^4*a)
end V2

#print axioms V2.independent_bounded
end
end RegularityTowerHeight
