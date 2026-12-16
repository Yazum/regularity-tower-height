import Papers.RegularityTowerHeight.VerticalMax
import Papers.RegularityTowerHeight.FiniteMixture
import Papers.RegularityTowerHeight.Diagonal
import Papers.RegularityTowerHeight.Rectangles

/- v2 §2.4. Control the equal-level corrections by the signed cyclic mixture bound. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] [DecidableEq X] {C : ℕ → Cells X}
    {W M : X × X → ℝ} {ξ : ℝ} {L : ℕ}
variable [NeZero L] {δ : ℝ}

def diagonalCost (C : ℕ → Cells X) (W : X × X → ℝ) (δ : ℝ)
    (s t : Draws L) (z : X × X) :=
  (supremumResponse (ancestors C z.1) (ancestors C z.2) (fun i => jump C W i)
    δ (cyclic s) (cyclic t))^2

theorem diagonal_mean [Nonempty X] (h : ChainClean C W ξ) (hδ : 0 < δ) :
    mean₂ (uniform (Draws L)) (fun s t => volume (uniform (X × X)) (diagonalCost C W δ s t)) ≤
      512*δ^2/((L:ℝ)*scales L)^2 * rise C W L := by
  let F := fun i : Fin L => jump C W i
  let E := fun z : X × X => energy (ancestors C z.1) (ancestors C z.2) F
  rw [mean₂_vol (uniform (Draws L)) _ (fun s t => diagonalCost C W δ s t)]
  refine le_trans ((unifLaw (X × X)).mono (g := fun z => 512*δ^2/((L:ℝ)*scales L)^2 * E z)
    (fun z => finite_mixture (p := ancestors C z.1) (q := ancestors C z.2)
      (fun i => condLaw _ _) (fun i => condLaw _ _) F hδ)) ?_
  rw [vol_smul _ E]
  unfold E F
  rw [mean_energy,jump_energy h]

theorem diagonal_sq (hw : Bounded W) (s t : Draws L)
    (z : X × X) {f g : X → ℝ} (hf : Bounded f) (hg : Bounded g)
    (hm : volume (posterior C (cyclic s) z.1) f ≤ δ)
    (hn : volume (posterior C (cyclic t) z.2) g ≤ δ) :
    (∑ i : Fin L, cyclic s i * cyclic t i * |integral₂ (cond (C i) z.1) (cond (C i) z.2)
      (jump C W i) f g|)^2 ≤ diagonalCost C W δ s t z := by
  rw [posterior,vol_blend] at hm hn
  have hpos (i) := mul_nonneg ((cyclic_law s).pos i) ((cyclic_law t).pos i)
  have hJ (i : Fin L) (w : X × X) : |jump C W i w| ≤ 1 := by
    have ha := project_bounds (axes C (i+1)) W hw w
    have hb := project_bounds (axes C i) W hw w
    change |project (axes C (i+1)) W w - project (axes C i) W w| ≤ 1
    exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
  refine pow_le_pow_left₀ (sum_nonneg fun i _ => mul_nonneg (hpos i) (abs_nonneg _)) ?_ 2
  unfold supremumResponse
  refine le_csSup ⟨∑ i, cyclic s i * cyclic t i * 1,?_⟩
    ⟨fun _ => f,fun _ => g,⟨fun _ => hf,hm⟩,⟨fun _ => hg,hn⟩,rfl⟩
  rintro _ ⟨u,v,hu,hv,rfl⟩
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (integral_uniform
    (condLaw _ _) (condLaw _ _) (hu.1 i) (hv.1 i) zero_le_one (hJ i)) (hpos i)
end V2

#print axioms V2.diagonal_mean
#print axioms V2.diagonal_sq
end
end RegularityTowerHeight
