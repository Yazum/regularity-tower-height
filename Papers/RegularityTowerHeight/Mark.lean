import Papers.RegularityTowerHeight.DataSpace
import Papers.RegularityTowerHeight.SiteRecovery

/- §3.1. Install the two initial encodings without changing the body product. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace DataSpace
variable {s ℓ : ℕ} {R Z J : Type*}
  (T : WordTable (Fin s × J) ℓ (1/2) (1/2))
  (L K : DataSpace s ℓ R Z → J)
  (F : DataSpace s ℓ R Z × DataSpace s ℓ R Z → ℝ)

def mark (z : DataSpace s ℓ R Z × DataSpace s ℓ R Z) :=
  if body z.1 then
    if body z.2 then F z else T.entry (site z.1,L z.1) (bit z.2)
  else if body z.2 then T.entry (site z.2,K z.2) (bit z.1) else 0

theorem mark_bounded (hf : Bounded F) : Bounded (mark T L K F) := by
  intro z
  unfold mark WordTable.entry
  split_ifs <;> first | exact hf z | norm_num

theorem mark_main {x y : DataSpace s ℓ R Z} (hx : body x) (hy : body y) :
    mark T L K F (x,y) = F (x,y) := by simp [mark,hx,hy]

theorem mark_left : Encodes (mark T L K F) body marker (fun x => (site x,L x)) T := by
  intro k x y hx hy
  simp [mark,hx,hy.1,hy.2]

theorem mark_right :
    Encodes (fun z => mark T L K F z.swap) body marker (fun y => (site y,K y)) T := by
  intro k y x hy hx
  simp [mark,hy,hx.1,hx.2]

theorem mark_symmetric (hf : ∀ z, F z.swap = F z) :
    ∀ z, mark T L L F z.swap = mark T L L F z := by
  rintro ⟨x,y⟩
  by_cases hx : body x <;> by_cases hy : body y <;> simp [mark,hx,hy]
  exact hf (x,y)

end DataSpace

#print axioms DataSpace.mark_bounded
#print axioms DataSpace.mark_left
#print axioms DataSpace.mark_right
#print axioms DataSpace.mark_symmetric
end
end RegularityTowerHeight
