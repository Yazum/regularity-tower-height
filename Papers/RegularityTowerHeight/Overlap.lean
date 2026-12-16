import Papers.RegularityTowerHeight.SignalProducts
import Papers.RegularityTowerHeight.GroupProbe
import Papers.RegularityTowerHeight.Selector

/- v2 (3.11). The overlap multiplier paid by a single side is at most three times the scale. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {T V H K : Type*} (f : T → H) (g : V → K) {d p q : ℝ}

def overlap (f : T → H) (p : ℝ) (x x' : T) :=
  flag (f x' = f x) + p⁻¹ * flag (x' = x)

theorem overlap_pos (hp : 0 ≤ p) (x x' : T) : 0 ≤ overlap f p x x' :=
  add_nonneg (flag_bounds _).1 (mul_nonneg (inv_nonneg.mpr hp) (flag_bounds _).1)

theorem overlap_le (hp : 0 < p) (x x' : T) (hx : f x' = f x) :
    (if x' = x then (1:ℝ) else p) ≤ p * overlap f p x x' := by
  unfold overlap flag
  rw [if_pos hx,mul_add,← mul_assoc,mul_inv_cancel₀ hp.ne']
  split <;> linarith

theorem product_charge (hd : 0 ≤ d) (hp : 0 < p) (hq : 0 < q)
    (x x' : T) (y y' : V) :
    target f g d p q allSix ((x,x'),(y,y')) ≤
      (d*p*q)^2 + (d*(p*q)^2)*(overlap f p x x' * overlap g q y y') := by
  rw [product_mean]
  split
  next h =>
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (overlap_le f hp x x' h.1) (overlap_le g hq y y' h.2)
      (by split <;> positivity) (mul_nonneg hp.le (overlap_pos f hp.le _ _))) (by positivity)) ?_
    apply le_add_of_nonneg_of_le (sq_nonneg _)
    exact le_of_eq (by ring)
  next =>
    rw [← sq]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (mul_nonneg (overlap_pos f hp.le _ _) (overlap_pos g hq.le _ _)))

variable {X : Type*} [Fintype X] {s : ℕ} {μ : X → ℝ}
    {P : SitePrediction μ (Fin s)} (A : Selection P) (L : X → T) {u : ℝ}

structure UpperGroups (A : Selection P) (L : X → T) (f : T → H) (u p : ℝ) : Prop where
  old : ∀ i h, groupMass (A.atom i) (fun x => f (L x)) h ≤ 2*u
  whole : ∀ i t, groupMass (A.atom i) L t ≤ u*p

theorem overlap_mean (hp : 0 < p) (ha : UpperGroups A L f u p) (i x) :
    volume (A.atom i) (fun z => overlap f p (L x) (L z)) ≤ 3*u := by
  simp only [overlap,vol_add,vol_smul]
  have h := ha.old i (f (L x))
  have k := mul_le_mul_of_nonneg_left (ha.whole i (L x)) (inv_nonneg.mpr hp.le)
  rw [mul_left_comm p⁻¹ u,inv_mul_cancel₀ hp.ne'] at k
  unfold groupMass at h k
  linarith only [h,k]
end V2

#print axioms V2.product_charge
#print axioms V2.overlap_mean
end
end RegularityTowerHeight
