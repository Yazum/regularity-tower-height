import Papers.RegularityTowerHeight.RealSeats
import Papers.RegularityTowerHeight.Atomless
import Papers.RegularityTowerHeight.ModelDensity

/- v2 §5.1. Realize a given enlarged partition on an atomless original space, preserving conditional block laws. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
open scoped unitInterval
variable {X L : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {π : X → L} {m k : ℕ}

def observe (π : X → L) (z : X × I) := π z.1

theorem visible_observe (hπ : Visible π) : Visible (observe π) :=
  fun i => measurable_fst (hπ i)

theorem lump_observe (μ : Measure X) (π : X → L) (i : L) :
    lump (enlarged μ) (observe π) Set.univ i = lump μ π Set.univ i := by
  have he : fibre (observe π) Set.univ i =
      fibre π Set.univ i ×ˢ (Set.univ : Set I) := by ext z; simp [fibre,observe]
  rw [lump,he,measureReal_def,enlarged,Measure.prod_prod,measure_univ,mul_one]
  rfl

def sizes (μ : Measure X) (P : Partition (X × I) k) (i : Fin k) :=
  (enlarged μ).real (P.cell i)

theorem sizes_law (μ : Measure X) [IsProbabilityMeasure μ] (P : Partition (X × I) k) : Law (sizes μ P) := by
  refine ⟨fun _ => measureReal_nonneg,?_⟩
  unfold sizes
  rw [P.split.mass,probReal_univ]

variable {P : Partition (X × I) k}

structure Removal (μ : Measure X) [Fintype L] (π : X → L) (P : Partition (X × I) k) (m : ℕ) where
  labels : EqualLabels μ (Colour m (sizes μ P)) m
  exactLaw : ∀ s : Pure m (sizes μ P), Models μ π m {x | labels.key x = .inl s}
    (ticket (enlarged μ) (observe π) (P.cell s.1))

theorem parent_size (hm : 0 < m) (s : Pure m (sizes μ P)) : 1 / (m:ℝ) ≤ (enlarged μ).real (P.cell s.1) := by
  have h : 1 ≤ ⌊(m:ℝ) * sizes μ P s.1⌋₊ := Nat.succ_le_of_lt
    ((Nat.zero_le s.2.val).trans_lt s.2.isLt)
  have hr := (Nat.cast_le (α := ℝ) |>.mpr h).trans
    (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) ((sizes_law μ P).pos _)))
  rw [Nat.cast_one] at hr
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m),mul_comm]
  exact hr

theorem remove_aux [Fintype L] (h : Atomless μ) (hπ : Visible π)
    (hm : 0 < m) (P : Partition (X × I) k) : Nonempty (Removal μ π P m) := by
  haveI := nonempty_of_isProbabilityMeasure μ
  haveI : Nonempty L := ⟨π (Classical.arbitrary X)⟩
  let K := fun i => ticket (enlarged μ) (observe π) (P.cell i)
  have hmarg (i) : RegularityTowerHeight.volume (sizes μ P) (fun j => K j i) =
      lump μ π Set.univ i := by
    simp only [RegularityTowerHeight.volume,sizes,K,ticket_joint,
      fibre_total (visible_observe hπ) P,lump_observe]
  obtain ⟨E,hE⟩ := realize (divisible h) hπ (sizes_law μ P)
    (fun i => ticket_law (visible_observe hπ) (P.measurable i)) hm hmarg
  exact ⟨⟨E,fun s => ⟨E.visible _,E.equal _,hE s⟩⟩⟩
end Measured
end V2

#print axioms V2.Measured.sizes_law
#print axioms V2.Measured.parent_size
#print axioms V2.Measured.remove_aux
end
end RegularityTowerHeight
