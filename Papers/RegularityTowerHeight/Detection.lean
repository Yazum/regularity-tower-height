import Papers.RegularityTowerHeight.DetectionFromNoise
import Papers.RegularityTowerHeight.SelectedMix
import Papers.RegularityTowerHeight.SwingData
import Papers.RegularityTowerHeight.Interference

/- v2 Lemma 3.2, both inequalities of (3.7), for an arbitrary region and arbitrary allowed selectors. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y : Type*} [Fintype X] [Fintype Y] {θ : ℝ}
    {μ : X → ℝ} {ν : Y → ℝ} {P : SitePrediction μ (Fin (siteCount θ))} {Q : SitePrediction ν (Fin (siteCount θ))}


variable {I : Type*} [Fintype I] {u p q ε : ℝ}
  {E : I → Pattern X Y} {U : Fin (siteCount θ) → Fin (siteCount θ) → Prop} {W : X × Y → ℝ}
  {σ : I → Fin (siteCount θ) → Y → ℝ} {R : I → SignFlips Q}

structure DetectionScale (θ a ε u p q : ℝ) : Prop where
  small : Small θ
  size : 0 < a
  tolerance : 0 < ε
  clip : 20*ε ≤ 1/4
  scale : 0 ≤ u
  row : 0 < p ∧ p ≤ 1
  col : 0 < q ∧ q ≤ 1
  weight : θ^2 ≤ u^2*p*q ∧ u^2*p*q ≤ 1/100

namespace Region
variable (h : Region P Q E U W σ R θ u p q ε) (A : Selection P) (B : Selection Q)
include h

theorem detection {a α : ℝ} (i : I)
    (hc : DetectionScale θ a ε u p q) (ht : a ≤ P.threshold)
    (hp : P.equalSites) (hq : Q.equalSites) (hm : event ν Q.body = 2/3)
    (hu : ∀ C F : Finset (Fin (siteCount θ)),
      |∑ z ∈ C, ∑ t ∈ F, (flag (U z t) - α)| ≤ θ^20 * (siteCount θ:ℝ)^2)
    (hx : LowerGroups A (E i).L (E i).f (10^4*a) p)
    (hy : LowerGroups B (E i).M (E i).g (10^4*a) q)
    (hx' : UpperGroups A (E i).L (E i).f u p)
    (hy' : UpperGroups B (E i).M (E i).g u q)
    (href : Reference A (E i).L (E i).f p) :
    selectedMass A B U / 100 - θ^20 ≤ regionCost P Q U (badClasses P Q W a ε) ∧
    α*A.total*B.total/100 - 2*θ^20 ≤ selectedMass A B U / 100 - θ^20 := by
  letI : NeZero (siteCount θ) := ⟨hc.small.site_budget.pos.ne'⟩
  have hg : (20*ε)^2 ≤ 1 := by
    have he := hc.tolerance
    exact pow_le_one₀ (by positivity) (hc.clip.trans (by norm_num))
  constructor
  · exact detect_from_noise A B U (E i).L (E i).M W (interference P E σ ε i) (R i)
      hc.small hc.size ht hc.tolerance hc.clip hc.scale hc.row.1 hc.row.2 hc.col.1 hc.col.2
      hc.weight.1 hc.weight.2 hp hm (h.rows i) (h.cols i) (h.tables i) (h.swing_data i)
      hx hy hx' hy' href (h.noise A B i hc.small hp hm hg ((sq_nonneg θ).trans hc.weight.1))
  have hu' := selected_mix_cut A B U hu hp hq
  linarith only [hu',pow_nonneg hc.small.pos.le 20]

end Region
end V2

#print axioms V2.Region.detection
end
end RegularityTowerHeight
