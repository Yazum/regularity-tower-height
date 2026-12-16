import Papers.RegularityTowerHeight.Reference
import Papers.RegularityTowerHeight.TestAverage

/- v2 §3.4. Detection does not read the column class. Only valid classes pay for bad pairs. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y T V H K : Type*} [Fintype X] [Fintype Y]
    {s : ℕ} {μ : X → ℝ} {ν : Y → ℝ}
    {P : SitePrediction μ (Fin s)} {Q : SitePrediction ν (Fin s)}
    (A : Selection P) (L : X → T)

theorem probe_range (i : P.part.Label) (t : T) (C : X → ℝ) (hc : Bounded C) (x : X) :
    0 ≤ probe (A.atom i) L C t x ∧ probe (A.atom i) L C t x ≤ P.part.post i x := by
  have h := mul_nonneg (A.atom_pos i x) (flag_bounds (L x = t)).1
  exact ⟨mul_nonneg h (hc x).1,(mul_le_of_le_one_right h (hc x).2).trans
    ((mul_le_of_le_one_right (A.atom_pos i x) (flag_bounds _).2).trans
      (mul_le_of_le_one_right ((P.part.conditional i).pos _) (A.range i x).2))⟩

theorem probe_valid (i : P.part.Label) (t : T) (C : X → ℝ)
    (h : 0 < ∑ x, probe (A.atom i) L C t x) : P.valid i := by
  by_contra hh
  have hz (x) : A.atom i x = 0 := by
    by_contra hx
    exact hh (A.atom_support hx).1
  simp [probe,hz] at h

def detects (u : X → ℝ) (W : X × Y → ℝ) (ε : ℝ) (P : SitePrediction μ (Fin s))
    (i : P.part.Label) (y : Y) :=
  4*ε < |testAverage W u y - sliceMean P (fun x y' => W (x,y')) i y|

def badClasses (P : SitePrediction μ (Fin s)) (Q : SitePrediction ν (Fin s))
    (W : X × Y → ℝ) (a ε : ℝ) (i : P.part.Label) (j : Q.part.Label) :=
  P.valid i ∧ Q.valid j ∧ ¬ Room W a a ε (P.part.post i) (Q.part.post j)

theorem slice_sub {a : ℝ} (ha : a ≤ P.threshold) (i : P.part.Label) (hi : P.valid i) :
    Submass (P.part.post i) a (fun x => P.part.post i x * flag (P.slice i x)) :=
  ⟨fun x => ⟨mul_nonneg ((P.part.conditional i).pos x) (flag_bounds _).1,
    mul_le_of_le_one_right ((P.part.conditional i).pos x) (flag_bounds _).2⟩,ha.trans hi⟩
end V2

#print axioms V2.probe_range
#print axioms V2.probe_valid
#print axioms V2.slice_sub
end
end RegularityTowerHeight
