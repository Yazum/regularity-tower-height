import Papers.RegularityTowerHeight.ActiveProbe
import Papers.RegularityTowerHeight.SwingTest

/- v2 §3.4. Conditional lower bound before applying the column selector. -/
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

theorem response_lower (ht : 0 < P.threshold) (he : 0 < ε) (hg : 20*ε ≤ 1/4)
    (i : P.part.Label) (x : X) (y : Y) (hx : A.atom i x ≠ 0)
    (hy : Q.body y) (hu : U (P.guess i) (Q.site y))
    (hc : D.signal f g (L x) (M y) ≠ 0) :
    1/2 - 16*testAverage (fun z => Z z ^ 2) (rowTest A L f D i (f (L x)) (g (M y))) y -
      sliceMean P (fun x y' => D.signal f g (L x) (M y')) i y ≤
      (flag (detection A L M D f g W ε i x y) +
        flag (detection A L M D f g W ε i x (R.flip (P.guess i) y)))/2 := by
  let u := rowTest A L f D i (f (L x)) (g (M y))
  let v := givenEvent (P.part.post i) (P.slice i)
  obtain ⟨hpos,hon⟩ := active_probe A L M D f g i x y hx hc
  have hnorm : Law (normalized u) := normalized_law
    (fun z => (probe_range A (fun z => f (L z)) i (f (L x))
      (fun z => bit (D.P (L z,g (M y)))) (fun _ => bounded_bit _) z).1) hpos
  have hv : Law v := given_law (P.part.conditional i) (ht.trans_le (A.atom_support hx).1)
  let T' := fun z => D.signal f g (L z) (M y)
  have aux (F G : X → ℝ) (hfg : ∀ z, P.slice i z →
      F z - G z = swing (Z (z,y)) (20*ε*T' z)) :
      1/2 - 16*volume (normalized u) (fun z => Z (z,y)^2) - volume v T' ≤
        (respond (normalized u) v F ε + respond (normalized u) v G ε)/2 := by
    refine swing_test hnorm hv he hg _ _ _ _ (fun _ => signal_pos _ _ _ _ _) ?_
      (fun z hz => hfg z (given_support hz))
    intro z hz
    have hz' : u z ≠ 0 := fun h => hz (by simp [normalized,h])
    obtain ⟨hsl,h1⟩ := hon z hz'
    have h := hfg z hsl
    rwa [show T' z = 1 from h1,mul_one] at h
  simp only [detection,hs.label]
  rcases hs.change (P.guess i) y hy hu with h|h
  · exact aux (fun z => W (z,y)) (fun z => W (z,R.flip (P.guess i) y)) h
  rw [add_comm (flag _) (flag _)]
  exact aux (fun z => W (z,R.flip (P.guess i) y)) (fun z => W (z,y)) h
end V2

#print axioms V2.response_lower
end
end RegularityTowerHeight
