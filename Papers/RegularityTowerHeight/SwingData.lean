import Papers.RegularityTowerHeight.Region

/- v2 §3.4. A regional kernel produces the claimed swing for both orientations of the sign. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y : Type*} [Fintype X] [Fintype Y] {s : ℕ}
    {μ : X → ℝ} {ν : Y → ℝ} {P : SitePrediction μ (Fin s)} {Q : SitePrediction ν (Fin s)}


variable {I : Type*} [Fintype I] [DecidableEq I] {θ u p q ε : ℝ}
  {E : I → Pattern X Y} {U : Fin s → Fin s → Prop} {W : X × Y → ℝ}
  {σ : I → Fin s → Y → ℝ} {R : I → SignFlips Q}

namespace Region
variable (h : Region P Q E U W σ R θ u p q ε)
include h

theorem current (i : I) (x y) (hx : P.body x) (hy : Q.body y) (hu : U (P.site x) (Q.site y)) :
    W (x,y) = clip (interference P E σ ε i (x,y) + (20*ε)*(E i).term P (σ i) x y) := by
  rw [h.value x y hx hy hu,regional,interference,
    ← sum_erase_add _ (fun j => (E j).term P (σ j) x y) (mem_univ i),mul_add]

theorem swing_data (i : I) :
    SwingData P U (E i).M (fun z => (E i).signal z.1 z.2) W
      (interference P E σ ε i) (R i) ε := by
  have flip (t x y) (hx : P.body x) (hy : Q.body y) (hu : U (P.site x) (Q.site y)) :
      W (x,(R i).flip t y) = clip (interference P E σ ε i (x,y) +
        (20*ε)*(siteSign t (P.site x)*(E i).term P (σ i) x y)) := by
    rw [h.current i _ _ hx ((h.body i t y).mpr hy) (by rwa [(R i).site]),
      h.unchanged,h.own_term]
  refine ⟨fun t y => h.fixed i t y i,h.body i,?_,?_⟩
  · intro t x y hx hy hu ht
    rw [flip t x y hx hy hu,h.current i x y hx hy hu,siteSign,if_neg ht,one_mul]
  intro z y hy hu
  have aux (x) (hx : P.atSite z x) := flip z x y hx.1 hy (by rwa [hx.2])
  rcases h.signs i z y with hσ|hσ
  · left
    intro x hx
    rw [aux x hx,h.current i x y hx.1 hy (by rwa [hx.2])]
    simp only [Pattern.term,hx.2,hσ,siteSign,if_true,one_mul,neg_mul,mul_neg,swing,
      sub_eq_add_neg]
  right
  intro x hx
  rw [aux x hx,h.current i x y hx.1 hy (by rwa [hx.2])]
  simp only [Pattern.term,hx.2,hσ,siteSign,if_true,one_mul,neg_mul,mul_neg,neg_neg,swing,
    sub_eq_add_neg]

end Region
end V2

#print axioms V2.Region.current
#print axioms V2.Region.swing_data
end
end RegularityTowerHeight
