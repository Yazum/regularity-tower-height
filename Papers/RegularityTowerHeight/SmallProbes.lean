import Papers.RegularityTowerHeight.StudyOrder
import Papers.RegularityTowerHeight.CancelTests

/- v2 (3.9). Both inverse masses under the activation measure. -/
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
variable [NeZero s] (hl : SiteUniform P L) (hm : SiteUniform Q M)
    (hd : GoodTables f g D d p q r) {τ : ℝ} (ht : 0 < τ) (hr : 0 ≤ r)
include hl hm hd ht hr

theorem small_row [Fintype H] (hp : 0 < p) (hp' : p ≤ 1) (ha : LowerGroups A L f τ p) :
    charged A B U L M D f g (fun i _ => inverseRow A L M D f g i) ≤
      (d*p*q*selectedMass A B U + r)/τ := by
  unfold charged
  refine le_trans (study_rows A B U (c := p/τ)
    (G := fun _ _ x y => bit (D.D (f (L x),g (M y))) * bit (D.Q (f (L x),M y)))
    (fun i _ y => row_cancel A L M D g ht hp ha i y)) ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ ht.le
  have h := (abs_le.mp (without_row A B U L M hl hm hd)).2
  linarith only [mul_le_mul_of_nonneg_left h hp.le, mul_le_of_le_one_left hr hp']

theorem small_col [Fintype K] (hq : 0 < q) (hq' : q ≤ 1) (hb : LowerGroups B M g τ q) :
    charged A B U L M D f g (fun _ j => inverseCol B L M D f g j) ≤
      (d*p*q*selectedMass A B U + r)/τ := by
  unfold charged
  refine le_trans (study_cols A B U (c := q/τ)
    (G := fun _ _ x y => bit (D.D (f (L x),g (M y))) * bit (D.P (L x,g (M y))))
    (fun _ j x => col_cancel B L M D f ht hq hb j x)) ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ ht.le
  have h := (abs_le.mp (without_col A B U L M hl hm hd)).2
  linarith only [mul_le_mul_of_nonneg_left h hq.le, mul_le_of_le_one_left hr hq']
end V2

#print axioms V2.small_row
#print axioms V2.small_col
end
end RegularityTowerHeight
