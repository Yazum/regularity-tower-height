import Papers.RegularityTowerHeight.Study
import Papers.RegularityTowerHeight.Tables

/- v2 §3.4. One-copy consequences for activation and for the integrals missing a row or column factor. -/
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
def allFirst : Masks := ((true,false),(true,false),(true,false))
def noP : Masks := ((true,false),(false,false),(true,false))
def noQ : Masks := ((true,false),(true,false),(false,false))

def activeMass (f : T → H) (g : V → K) (D : Tables T V H K) :=
  study A B U (fun _ _ x y => D.signal f g (L x) (M y))

variable [NeZero s] (hl : SiteUniform P L) (hm : SiteUniform Q M)
  (hd : GoodTables f g D d p q r)

include hl hm hd in
theorem same_point (m : Masks) :
    |study A B U (fun _ _ x y => D.product f g m ((L x,L x),(M y,M y)) -
      target f g d p q m ((L x,L x),(M y,M y)))| ≤ r := by
  have h := estimate_second U A.repeatPoint B.repeatPoint L M hl hm _ (hd m)
  unfold study at *
  simp_rw [repeat_second] at h
  exact h

include hl hm hd in
theorem activation_mass :
    |activeMass A B U L M f g D - (d*p*q)*selectedMass A B U| ≤ r := by
  have h := same_point A B U L M hl hm hd allFirst
  simp only [allFirst,Tables.product,target,readPair,readMean,sampled,pairMean,
    endpoint,pick,if_true,Bool.false_eq_true,if_false,mul_one,old,row,col,study_sub,study_const] at h
  exact h

include hl hm hd in
theorem without_row :
    |study A B U (fun _ _ x y => bit (D.D (f (L x),g (M y))) * bit (D.Q (f (L x),M y))) -
      (d*q)*selectedMass A B U| ≤ r := by
  have h := same_point A B U L M hl hm hd noP
  simp only [noP,Tables.product,target,readPair,readMean,sampled,pairMean,
    endpoint,pick,if_true,Bool.false_eq_true,if_false,mul_one,old,col,study_sub,study_const] at h
  exact h

include hl hm hd in
theorem without_col :
    |study A B U (fun _ _ x y => bit (D.D (f (L x),g (M y))) * bit (D.P (L x,g (M y)))) -
      (d*p)*selectedMass A B U| ≤ r := by
  have h := same_point A B U L M hl hm hd noQ
  simp only [noQ,Tables.product,target,readPair,readMean,sampled,pairMean,
    endpoint,pick,if_true,Bool.false_eq_true,if_false,mul_one,old,row,study_sub,study_const] at h
  exact h
end V2

#print axioms V2.same_point
#print axioms V2.activation_mass
#print axioms V2.without_row
#print axioms V2.without_col
end
end RegularityTowerHeight
