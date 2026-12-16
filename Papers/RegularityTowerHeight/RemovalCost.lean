import Papers.RegularityTowerHeight.RemovalRegular
import Papers.RegularityTowerHeight.Charge

/- v2 §5.1. Every original pair retains exactly its old weight budget before the spare-class charge. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
open scoped unitInterval
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W V : X × Y → ℝ} {ξ : ℝ}
variable {L N : Type*} [Fintype L] [Fintype N] {m k l n : ℕ} {p : Params} {δ : ℝ}
    {π : X → L} {obs : Y → N} {D : L × N → ℝ}
    {P : Partition (X × I) l} {Q : Partition (Y × I) n}

def Removal.cells (E : Removal μ π P m) : Partition X m :=
  E.labels.cells (Fintype.equivFinOfCardEq (colour_count (sizes_law μ P) m)).symm

theorem Removal.mass (E : Removal μ π P m) (i : Fin m) :
    μ.real (E.cells.cell i) = 1/m := E.labels.cells_mass _ _

theorem removal_weight (hm : 0 < m) (hδ : 0 < δ) (hl : δ ≤ 1)
    (hu : δ ≤ p.u) (hv : δ ≤ p.v) (he : δ ≤ p.ε)
    (hμ : Atomless μ) (hν : Atomless ν)
    (h : Kernel W) (hπ : Visible π) (hobs : Visible obs) (hd : Bounded D)
    (hc : Close μ ν W (pull D π obs) (cutSize m δ))
    (E : Removal μ π P m) (F : Removal ν obs Q m)
    (hk : 10 * (k:ℝ) ≤ p.b * m) (hi : l ≤ k) (hj : n ≤ k)
    (hcost : fracWeight (enlarged μ) (enlarged ν) (ignoreAux W) p P Q ≤ p.b) :
    fracWeight μ ν W (relaxed p) E.cells F.cells ≤ 2*p.b := by
  let R := fun i j =>
    fracOK (enlarged μ) (enlarged ν) (ignoreAux W) p (P.cell i) (Q.cell j)
  refine (h.frac_weight (divisible hμ) (divisible hν) _ _).trans ?_
  unfold Removal.cells
  refine charge (sizes_law μ P) (sizes_law ν Q) E.labels F.labels _ _ R
    (removal_ok hm hδ hl hu hv he h hπ hobs hd hc E F) ?_ hm
    (by simpa using hi) (by simpa using hj) hk
  refine le_trans ?_ hcost
  unfold RegularityTowerHeight.volume fracWeight sizes
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  unfold R
  by_cases hh : fracOK (enlarged μ) (enlarged ν) (ignoreAux W) p (P.cell i) (Q.cell j) <;> simp [hh]
end Measured
end V2

#print axioms V2.Measured.Removal.mass
#print axioms V2.Measured.removal_weight
end
end RegularityTowerHeight
