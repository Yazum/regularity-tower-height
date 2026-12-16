import Papers.RegularityTowerHeight.BlockSlots
import Papers.RegularityTowerHeight.OrientedSites
import Papers.RegularityTowerHeight.Residue
import Papers.RegularityTowerHeight.ResetAdvance
import Papers.RegularityTowerHeight.BlockIncrease

/- v2 §4.1. One symmetric body table on a common product space. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open DataSpace
abbrev Zone (L r m : ℕ) := (Fin L × Fin r) ⊕ Fin m
abbrev Signals (L V r : ℕ) := Zone (V*(L+1)) r (V*(L+1))
abbrev Space (θ : ℝ) (L V r ℓ : ℕ) := World θ (V*(L+1)) ℓ (Signals L V r)

set_option maxRecDepth 4096 in
structure Layout (θ : ℝ) (L V m : ℕ) where
  D : Scales (10^4*θ)
  B : OrdinaryFamily θ (V*(L+1)) D.r
  R : ResetFamily θ (V*(L+1))
  A : Cell (siteCount θ) → Option (Bool × Zone L D.r m)

namespace Layout
variable {θ : ℝ} {L V m ℓ : ℕ} (F : Layout θ L V m)
    [∀ i, NeZero (widths θ i)]

abbrev Point (ℓ : ℕ) := Space θ L V F.D.r ℓ

def values : Zone L F.D.r m → F.Point ℓ → F.Point ℓ → ℝ
  | .inl (t,k) => ordinaryOn (slot (V := V) t) (fun b => Sum.inl (slot t b,k)) F.D F.B k
  | .inr c => resetsOn (I := Residue V c) (fun b => turn L b.val)
      (fun b => Sum.inr (turn L b.val)) F.R θ

def table : F.Point ℓ × F.Point ℓ → ℝ := orient F.A site F.values

theorem bounded : Bounded (F.table (ℓ := ℓ)) := by
  have hc (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  apply orient_bounded
  rintro (⟨t,k⟩|c) x y <;> exact hc _

theorem symmetric (p : F.Point ℓ × F.Point ℓ) : F.table p.swap = F.table p :=
  orient_symm F.A site F.values p

theorem reads {z : Zone L F.D.r m} {x y : F.Point ℓ}
    (h : siteOrientation F.A z (site x) (site y)) : F.table (x,y) = F.values z x y :=
  orient_read F.A site F.values h

end Layout
end V2

#print axioms V2.Layout.bounded
#print axioms V2.Layout.symmetric
#print axioms V2.Layout.reads
end
end RegularityTowerHeight
