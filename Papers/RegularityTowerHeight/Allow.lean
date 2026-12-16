import Papers.RegularityTowerHeight.RegularDetection
import Papers.RegularityTowerHeight.SmallProbes

/- v2 (3.12). Detecting columns under the activation measure, with τ = 10⁴ a. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y T V H K : Type*} [Fintype X] [Fintype Y] [Fintype T] [Fintype V]
    {s : ℕ} {μ : X → ℝ} {ν : Y → ℝ}
    {P : SitePrediction μ (Fin s)} {Q : SitePrediction ν (Fin s)}
    (A : Selection P) (B : Selection Q) (U : Fin s → Fin s → Prop)
    (L : X → T) (M : Y → V) {f : T → H} {g : V → K}
    {D : Tables T V H K} {d p q r : ℝ}
variable [NeZero s] [Fintype H] [Fintype K] {a ε : ℝ} (W : X × Y → ℝ)

theorem allow (hl : SiteUniform P L) (hm : SiteUniform Q M)
    (hd : GoodTables f g D d p q r) (ha : 0 < a) (ht : a ≤ P.threshold) (he : 0 ≤ ε)
    (hr : 0 ≤ r) (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (hx : LowerGroups A L f (10^4*a) p) (hy : LowerGroups B M g (10^4*a) q) :
    charged A B U L M D f g (fun i _ x y => flag (detection A L M D f g W ε i x y)) ≤
      charged A B U L M D f g (fun i j _ _ => flag (badClasses P Q W a ε i j)) +
      (d*p*q*selectedMass A B U + r)/2000 := by
  have ht' : 0 < 10^4*a := by positivity
  have h₁ := small_row A B U L M hl hm hd ht' hr hp hp' hx
  have h₂ := small_col A B U L M hl hm hd ht' hr hq hq' hy
  refine (regular_allow A B U L M D f g W ha ht he).trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ ha.le)
    (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans ?_
  apply le_of_eq
  field_simp
  ring
end V2

#print axioms V2.allow
end
end RegularityTowerHeight
