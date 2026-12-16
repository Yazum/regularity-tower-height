import Papers.RegularityTowerHeight.ResidueIteration
import Papers.RegularityTowerHeight.InitialCover
import Papers.RegularityTowerHeight.TypeObstruction

/- v2 §3.5. Add the two word encodings and apply the iterative obstruction to all auxiliary partitions. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open DataSpace
variable {θ a b ε : ℝ} {H ℓ m : ℕ}
    [NeZero m] [NeZero ℓ] [NeZero (siteCount θ)] [∀ i, NeZero (widths θ i)]

    (A : Fin (siteCount θ) → Fin (siteCount θ) → Fin m) (D : ResetFamily θ H)
    (T : WordTable (Fin (siteCount θ) × Alphabet θ 0) ℓ (1/2) (1/2))

def twoSided (A : Fin (siteCount θ) → Fin (siteCount θ) → Fin m) (D : ResetFamily θ H)
    (T : WordTable (Fin (siteCount θ) × Alphabet θ 0) ℓ (1/2) (1/2)) (ε : ℝ) :
    World θ H ℓ (Fin H) × World θ H ℓ (Fin H) → ℝ :=
  mark T (label 0) (fun _ => 0) (independentBody A D ε)

omit [NeZero m] [NeZero ℓ] [NeZero (siteCount θ)] in
theorem two_bounded : Bounded (twoSided A D T ε) :=
  mark_bounded T _ _ _ (independent_bounded A D)

set_option maxHeartbeats 800000 in
theorem two_forces (h : ResidueData A D a b ε)
    (hℓ : 6*(ℓ:ℝ)*a ≤ 1) (hh : 8*(a+6*b) ≤ 1/100000) :
    Shores.Forces (uniform (World θ H ℓ (Fin H))) (uniform (World θ H ℓ (Fin H))) (twoSided A D T ε)
      ⟨a,a,b,ε⟩ (cutoff (widths θ H)) := by
  intro P Q hb
  have ha := h.params.small.pos.trans_le h.params.size
  have he : ε < 1/2 := by linarith only [h.params.clip]
  have ht : 10^4*a ≤ 1/1000 := by linarith only [h.params.test]
  change P.cost Q (twoSided A D T ε) a a ε ≤ b at hb
  let L : World θ H ℓ (Fin H) → Alphabet θ 0 := label 0
  let K : World θ H ℓ (Fin H) → Alphabet θ 0 := fun _ => 0
  let F := independentBody (ℓ := ℓ) A D ε
  have hr := (P.cost_transpose Q (twoSided A D T ε) a a ε).trans_le hb
  obtain ⟨g,hg,h₀⟩ := initial_cover P Q
    (mark_left T L K F) ha he hℓ hb hh ht
  obtain ⟨k,hk,_⟩ := initial_cover Q P
    (mark_right T L K F) ha he hℓ hr hh ht
  exact independent_iteration P Q g k (twoSided A D T ε) A D h
    (fun _ _ hx hy => mark_main T L K F hx hy) hg hk hb h₀
end V2

#print axioms V2.two_bounded
#print axioms V2.two_forces
end
end RegularityTowerHeight
