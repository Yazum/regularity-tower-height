import Papers.RegularityTowerHeight.BlockAdvance
import Papers.RegularityTowerHeight.WorldCount
import Papers.RegularityTowerHeight.InitialCover
import Papers.RegularityTowerHeight.TypeObstruction

/- v2 §4.2. Iterate the resets on the same posterior partition and force the terminal count. -/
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

theorem iterate [NeZero m] (h : F.Ready)
    (hw : ∀ x y, body x → body y → W (x,y) = F.table (x,y))
    (hb : P.cost P W θ θ θ ≤ θ) (hp : (DataSpace.predict P g (1/10000)).siteError ≤ 1/100000)
    (he : F.err P g 0 < 2/3*(1/100)) :
    cutoff (widths θ (V*(L+1))) < P.count := by
  have hh (b : Fin (V+1)) : F.err P g (boundary L b) < 2/3*(1/100) := by
    induction b using Fin.induction with
    | zero =>
      have hz : boundary L (0 : Fin (V+1)) = 0 := by ext;simp [boundary]
      rwa [hz]
    | succ b ih => exact F.restart P g W h hw hb hp b (F.advance P g W h hw hb b ih)
  have hl := hh (Fin.last V)
  have heq : boundary L (Fin.last V) = Fin.last (V*(L+1)) := by ext;simp [boundary]
  rw [heq] at hl
  exact last_count P g h.small le_rfl hl.le

variable (T : WordTable (Fin (siteCount θ) × Alphabet θ 0) ℓ (1/2) (1/2))

def kernel : F.Point ℓ × F.Point ℓ → ℝ := mark T (label 0) (label 0) F.table

omit [NeZero ℓ] [NeZero (siteCount θ)] in
theorem kernel_bounded : Bounded (F.kernel T) := mark_bounded T _ _ _ F.bounded

omit [NeZero ℓ] [NeZero (siteCount θ)] in
theorem kernel_symm : ∀ z, F.kernel T z.swap = F.kernel T z :=
  mark_symmetric T _ _ F.symmetric

set_option maxHeartbeats 800000 in
theorem forces [NeZero m] (h : F.Ready) (hℓ : 6*(ℓ:ℝ)*θ ≤ 1)
    (hh : 8*(θ+6*θ) ≤ 1/100000) :
    Shores.ForcesCommon (uniform (F.Point ℓ)) (F.kernel T) θ (cutoff (widths θ (V*(L+1)))) := by
  intro Q hb
  have he : θ < 1/2 := by linarith only [h.test]
  have ht : 10^4*θ ≤ 1/1000 := by linarith only [h.test]
  let X : F.Point ℓ → Alphabet θ 0 := label 0
  obtain ⟨k,hk,h₀⟩ := initial_cover Q Q
    (mark_left T X X F.table) h.small.pos he hℓ hb hh ht
  exact F.iterate Q k (F.kernel T) h (fun _ _ hx hy => mark_main T X X F.table hx hy)
    hb hk h₀

end Layout
end V2

#print axioms V2.Layout.iterate
#print axioms V2.Layout.kernel_symm
#print axioms V2.Layout.kernel_bounded
#print axioms V2.Layout.forces
end
end RegularityTowerHeight
