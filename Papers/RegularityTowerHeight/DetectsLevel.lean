import Papers.RegularityTowerHeight.Detection

/- v2 §§3.5–4.2. Apply detection at a specified level and specialize its scale to a reset. -/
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


def DetectsLevel (P : SitePrediction μ (Fin (siteCount θ))) (Q : SitePrediction ν (Fin (siteCount θ)))
    (E : Pattern X Y) (a u p q α cost : ℝ) :=
  ∀ A : Selection P, ∀ B : Selection Q, LowerGroups A E.L E.f (10^4*a) p →
    LowerGroups B E.M E.g (10^4*a) q → UpperGroups A E.L E.f u p → UpperGroups B E.M E.g u q →
    Reference A E.L E.f p → α*A.total*B.total/100 - 2*θ^20 ≤ cost

theorem Region.detects_level (h : Region P Q E U W σ R θ u p q ε) (i : I)
    {a α : ℝ} (hc : DetectionScale θ a ε u p q) (ht : a ≤ P.threshold)
    (hp : P.equalSites) (hq : Q.equalSites) (hm : event ν Q.body = 2/3)
    (hu : SiteBound U α (θ^20)) :
    DetectsLevel (θ := θ) P Q (E i) a u p q α (regionCost P Q U (badClasses P Q W a ε)) := by
  intro A B h₁ h₂ h₃ h₄ hr
  obtain ⟨h₅,h₆⟩ := h.detection A B i hc ht hp hq hm hu.rect h₁ h₂ h₃ h₄ hr
  exact h₆.trans h₅

def resetPattern {T V : Type} [Fintype T] [Fintype V] [Nonempty T] [Nonempty V]
    (L : X → T) (M : Y → V) (D : Tables T V Unit V) : Pattern X Y where
  T := T
  V := V
  H := Unit
  K := V
  L := L
  M := M
  f := fun _ => ()
  g := id
  D := D

theorem reset_scale {a : ℝ} (ht : Small θ) (ha : θ ≤ a) (ha' : 10^4*a ≤ 1/10^6)
    (he : 0 < ε) (he' : 20*ε ≤ 1/4) :
    DetectionScale θ a ε 1 (10^4*a/(1/1000)) 1 := by
  have h := ht.pos.trans_le ha
  refine ⟨ht,h,he,he',by norm_num,⟨by positivity,by linarith⟩,⟨by norm_num,le_rfl⟩,?_⟩
  constructor <;> linarith only [mul_le_of_le_one_right ht.pos.le ht.one,ha,h,ha']
end V2

#print axioms V2.Region.detects_level
#print axioms V2.reset_scale
end
end RegularityTowerHeight
