import Papers.RegularityTowerHeight.LossIncrement
import Papers.RegularityTowerHeight.DetectsLevel

/- v2 §4.2. The same selector on both sides contributes its square at the same scale. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {θ α cost : ℝ} {X : Type*} [Fintype X] {μ : X → ℝ}
  (P : SitePrediction μ (Fin (siteCount θ))) {H T : Type} [Fintype H] [Fintype T]
  [Nonempty H] [Nonempty T] (L : X → H) (M : X → T)
  (D : Scales (10^4*θ)) (j : Fin D.r)

def ordinaryPattern (B : Tables (H × T) (H × T) H H) : Pattern X X where
  T := H × T
  V := H × T
  H := H
  K := H
  L := pairLabel L M
  M := pairLabel L M
  f := Prod.fst
  g := Prod.fst
  D := B

def Scales.prob {τ : ℝ} (D : Scales τ) (j : Fin D.r) := τ/D.q j

theorem Scales.prob_bounds {τ : ℝ} (D : Scales τ) (j : Fin D.r) :
    0 < D.prob j ∧ D.prob j ≤ 1 :=
  ⟨div_pos D.pos (D.positive j),(div_le_one (D.positive j)).mpr (D.lower j)⟩

theorem Scales.weight {τ : ℝ} (D : Scales τ) (j : Fin D.r) :
    (D.q j)^2 * D.prob j * D.prob j = τ^2 := by
  have h := D.positive j
  unfold prob
  field_simp

theorem ordinary_scale (ht : Small θ) (hm : 10^4*θ ≤ 1/10^6) :
    DetectionScale θ θ θ (D.q j) (D.prob j) (D.prob j) := by
  refine ⟨ht,ht.pos,ht.pos,by linarith,(D.positive j).le,
    D.prob_bounds j,D.prob_bounds j,?_⟩
  rw [D.weight]
  constructor
  · exact pow_le_pow_left₀ ht.pos.le (by linarith [ht.pos]) _
  · exact (pow_le_pow_left₀ (by linarith [ht.pos]) hm 2).trans (by norm_num)

def gain := (ordinary P L M D j).total

theorem ordinary_square (B : Tables (H × T) (H × T) H H)
    (hm : 10^4*θ ≤ 1/10^6) (hi : P.threshold = 1/10000)
    (h : DetectsLevel (θ := θ) P P (ordinaryPattern L M B) θ (D.q j)
      (D.prob j) (D.prob j) α cost) :
    α * (gain P L M D j)^2 / 100 ≤ cost + 2*θ^20 := by
  obtain ⟨hl,hu⟩ := ordinary_groups P L M D j
  have hr := ordinary_reference P L M D hm (by rw [hi];norm_num) j
  have he := h (ordinary P L M D j) (ordinary P L M D j) hl hl hu hu hr
  unfold gain
  rw [sq,← mul_assoc]
  exact sub_le_iff_le_add.mp he
end V2

#print axioms V2.Scales.weight
#print axioms V2.ordinary_scale
#print axioms V2.ordinary_square
end
end RegularityTowerHeight
