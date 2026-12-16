import Papers.RegularityTowerHeight.SecondMoment

/- v2 (3.10). A fresh row uses the whole slice while the column stays fixed. -/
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
def Reference (A : Selection P) (L : X → T) (f : T → H) (p : ℝ) :=
  ∀ i x, A.atom i x ≠ 0 →
    groupMass (givenEvent (P.part.post i) (P.slice i)) L (L x) +
      p * groupMass (givenEvent (P.part.post i) (P.slice i)) (fun z => f (L z)) (f (L x))
      ≤ 1/50

def sliceMean (P : SitePrediction μ (Fin s)) (W : X → Y → ℝ) (i : P.part.Label) (y : Y) :=
  volume (givenEvent (P.part.post i) (P.slice i)) (fun x => W x y)

omit [Fintype Y] [Fintype T] [Fintype V] in
theorem reference_draw (f : T → H) (g : V → K)
    (hp : 0 ≤ p) (hw : 0 ≤ d*p*q) (ht : d*p*q ≤ 1/100)
    (ha : Reference A L f p) (i : P.part.Label) (x : X) (y : V) (hx : A.atom i x ≠ 0) :
    volume (givenEvent (P.part.post i) (P.slice i))
      (fun z => target f g d p q allSix ((L x,L z),(y,y))) ≤ 3/100*(d*p*q) := by
  have he : 0 < event (P.part.post i) (P.slice i) := by
    have hz := (A.atom_pos i x).lt_of_ne (Ne.symm hx)
    exact (hz.trans_le (single_le_sum (s := univ) (f := A.atom i)
      (fun z _ => A.atom_pos i z) (mem_univ x))).trans_le (A.mass_slice i)
  have law := given_law (P.part.conditional i) he
  refine (law.mono (fun z => reference_mean f g d p q (L x) (L z) y hw hp)).trans ?_
  rw [vol_smul,vol_add,law.const,vol_add,vol_smul,mul_comm (3/100 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hw
  have h := ha i x hx
  unfold groupMass at h
  linarith only [ht,h]

theorem reference_signal [NeZero s] (hl : SiteUniform P L) (hm : SiteUniform Q M)
    (hd : GoodTables f g D d p q r) (hp : 0 ≤ p) (hw : 0 ≤ d*p*q) (ht : d*p*q ≤ 1/100)
    (ha : Reference A L f p) :
    charged A B U L M D f g
      (fun i _ _ y => sliceMean P (fun x y' => D.signal f g (L x) (M y')) i y) ≤
      3/100*(d*p*q)*selectedMass A B U + r := by
  have hc := two_signals A B U L M hl hm hd A.inSlice B.repeatPoint
    (c := 3/100*(d*p*q)) (by
      intro i j x y hx _hy
      simpa [second,volume,tensor,Fintype.sum_prod_type,Selection.inSlice,
        Selection.repeatPoint,flag] using reference_draw A L f g hp hw ht ha i x (M y) hx)
  simpa [sliceMean,volume,tensor,Fintype.sum_prod_type,Selection.inSlice,
    Selection.repeatPoint,flag] using hc
end V2

#print axioms V2.reference_draw
#print axioms V2.reference_signal
end
end RegularityTowerHeight
