import Papers.RegularityTowerHeight.ActiveProbe

/- v2 §3.4. The row response reads only the sign at its own site. The class of the column may change. -/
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

theorem other_responses (i : P.part.Label) (x : X) (y : Y)
    (hy : Q.body y) (hu : U (P.guess i) (Q.site y))
    (t : Fin s) (ht : t ≠ P.guess i) :
    detection A L M D f g W ε i x (R.flip t y) = detection A L M D f g W ε i x y := by
  have h (u : X → ℝ) (hu' : ∀ z, u z ≠ 0 → P.slice i z) :
      volume u (fun z => W (z,R.flip t y)) = volume u (fun z => W (z,y)) := by
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : u z = 0
    · simp [hz]
    have hsl := hu' z hz
    simp only [hs.other t z y hsl.1 hy (by rwa [hsl.2]) (by rwa [hsl.2])]
  let u := rowTest A L f D i (f (L x)) (g (M y))
  have hr (z) (hz : normalized u z ≠ 0) : P.slice i z :=
    (row_support A L D f i (f (L x)) (g (M y)) z (show u z ≠ 0 from
      fun h' => hz (by simp [normalized,h']))).1
  simp only [detection,hs.label,detects,sliceMean,testAverage]
  rw [h (normalized u) hr, h (givenEvent (P.part.post i) (P.slice i))
    (fun z hz => given_support hz)]

def response (A : Selection P) (L : X → T) (M : Y → V) (D : Tables T V H K)
    (f : T → H) (g : V → K) (W : X × Y → ℝ) (ε : ℝ) (Q : SitePrediction ν (Fin s))
    (i : P.part.Label) (x : X) (y : Y) :=
  if Q.body y then D.signal f g (L x) (M y)*flag (detection A L M D f g W ε i x y) else 0

theorem response_center [NeZero s] (hp : P.equalSites) (hm : event ν Q.body = 2/3) :
    |study A B U (fun i _ => centered P R (response A L M D f g W ε Q) i)| ≤
      1/Real.sqrt s := by
  apply signed_study A B U R _ hp hm
  apply center_by_site
  · intro i x y
    rcases signal_bit D f g (L x) (M y) with h|h <;>
      simp [response,h,flag]
    split_ifs <;> norm_num
  intro i x y _ hu t ht
  by_cases hy : Q.body y
  · simp only [response,hs.body,if_pos hy,hs.label,
      other_responses A U L M D f g W Z R hs i x y hy hu t ht]
  simp [response,hs.body,hy]
end V2

#print axioms V2.other_responses
#print axioms V2.response_center
end
end RegularityTowerHeight
