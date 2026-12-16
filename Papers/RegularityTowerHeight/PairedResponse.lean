import Papers.RegularityTowerHeight.Response
import Papers.RegularityTowerHeight.ResponseCenter
import Papers.RegularityTowerHeight.IntegrateTest

/- v2 §3.4. Restore the column selector after averaging over the two current signs. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y T V H K : Type*} [Fintype X] [Fintype Y]
    {s : ℕ} {μ : X → ℝ} {ν : Y → ℝ}
    {P : SitePrediction μ (Fin s)} {Q : SitePrediction ν (Fin s)}
    (A : Selection P) (B : Selection Q) (U : Fin s → Fin s → Prop)
    (L : X → T) (M : Y → V) {f : T → H} {g : V → K}
    (D : Tables T V H K)
variable (f : T → H) (g : V → K) (W Z : X × Y → ℝ) (R : SignFlips Q) {ε : ℝ}


variable (hs : SwingData P U M (fun z => D.signal f g (L z.1) (M z.2)) W Z R ε)
include hs

theorem paired_response (ht : 0 < P.threshold) (he : 0 < ε) (hg : 20*ε ≤ 1/4)
    (i : P.part.Label) (x : X) (y : Y) (hx : A.atom i x ≠ 0)
    (hy : Q.body y) (hu : U (P.guess i) (Q.site y)) :
    D.signal f g (L x) (M y) *
      (1/2 - 16*testAverage (fun z => Z z ^ 2) (rowTest A L f D i (f (L x)) (g (M y))) y -
        sliceMean P (fun x y' => D.signal f g (L x) (M y')) i y) ≤
      D.signal f g (L x) (M y) * flag (detection A L M D f g W ε i x y) -
        centered P R (response A L M D f g W ε Q) i x y := by
  simp only [centered,response,hs.body,if_pos hy,hs.label]
  by_cases hc : D.signal f g (L x) (M y) = 0
  · simp [hc]
  have h := response_lower A U L M D f g W Z R hs ht he hg i x y hx hy hu hc
  linarith only [mul_le_mul_of_nonneg_left h (signal_pos f g D (L x) (M y))]

theorem integrate_responses [Fintype H] [Fintype K]
    (ht : 0 < P.threshold) (he : 0 < ε) (hg : 20*ε ≤ 1/4) :
    activeMass A B U L M f g D / 2 -
      16*charged A B U L M D f g (fun _ _ x y => Z (x,y)^2) -
      charged A B U L M D f g (fun i _ _ y =>
        sliceMean P (fun x y' => D.signal f g (L x) (M y')) i y) ≤
    charged A B U L M D f g (fun i _ x y => flag (detection A L M D f g W ε i x y)) -
      study A B U (fun i _ => centered P R (response A L M D f g W ε Q) i) := by
  have hv := study_mono A B U
    (F := fun i _ x y => D.signal f g (L x) (M y) *
      (1/2 - 16*testAverage (fun z => Z z ^ 2) (rowTest A L f D i (f (L x)) (g (M y))) y -
        sliceMean P (fun x y' => D.signal f g (L x) (M y')) i y))
    (G := fun i _ x y => D.signal f g (L x) (M y) * flag (detection A L M D f g W ε i x y) -
        centered P R (response A L M D f g W ε Q) i x y)
    (fun i j x y hx hy hu => paired_response A U L M D f g W Z R hs ht he hg i x y hx
      (B.atom_support hy).2.1 (by rwa [(B.atom_support hy).2.2]))
  rw [← integrate_test A B U L M D f g (fun z => Z z ^ 2)]
  simp only [mul_sub,mul_left_comm (D.signal _ _ _ _) 16,mul_comm (D.signal _ _ _ _) (1/2 : ℝ),
    study_sub,study_smul] at hv
  rw [div_eq_inv_mul,← one_div]
  exact hv
end V2

#print axioms V2.paired_response
#print axioms V2.integrate_responses
end
end RegularityTowerHeight
