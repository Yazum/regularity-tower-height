import Papers.RegularityTowerHeight.TopSlice

/- v2 §5.1. Arbitrarily small positive pieces and an extension of at least half the possible gain. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {A : Set X} {r : ℝ}

/-- No positive measurable atom. Nullity of individual points alone would not suffice. -/
def Atomless (μ : Measure X) :=
  ∀ A, MeasurableSet A → 0 < μ.real A →
    ∃ B ⊆ A, MeasurableSet B ∧ 0 < μ.real B ∧ μ.real B < μ.real A

theorem tiny_subset (h : Atomless μ) (hA : MeasurableSet A) (ha : 0 < μ.real A)
    (hr : 0 < r) : ∃ S ⊆ A, MeasurableSet S ∧ 0 < μ.real S ∧ μ.real S ≤ r := by
  obtain ⟨n,hn⟩ := exists_nat_gt (μ.real A / r)
  have he : μ.real A < n*r := (div_lt_iff₀ hr).mp hn
  clear hn
  induction n generalizing A with
  | zero => simp only [Nat.cast_zero,zero_mul] at he;exact (ha.not_ge he.le).elim
  | succ n ih =>
    rcases le_or_gt (μ.real A) r with hle|hlt
    · exact ⟨A,Set.Subset.rfl,hA,ha,hle⟩
    obtain ⟨S,hs,hS,hs',hs''⟩ := h A hA ha
    rcases le_or_gt (μ.real S) r with hle|hlt'
    · exact ⟨S,hs,hS,hs',hle⟩
    have hd := measureReal_diff hs hS (μ := μ)
    rw [Nat.cast_succ] at he
    obtain ⟨T,ht,hT,ht',ht''⟩ := ih (hA.diff hS) (by linarith only [hd,hs''])
      (by linarith only [hd,hlt',he])
    exact ⟨T,ht.trans Set.diff_subset,hT,ht',ht''⟩

def Choices (μ : Measure X) (A : Set X) (r : ℝ) :=
  {S : Set X // S ⊆ A ∧ MeasurableSet S ∧ μ.real S ≤ r}

omit [IsFiniteMeasure μ] in
theorem extend (S : Choices μ A r) :
    ∃ T : Choices μ A r, S.val ⊆ T.val ∧
      ∀ U : Choices μ A r, S.val ⊆ U.val →
        μ.real U.val - μ.real S.val ≤ 2 * (μ.real T.val - μ.real S.val) := by
  let D := {d : ℝ | ∃ U : Choices μ A r, S.val ⊆ U.val ∧ d = μ.real U.val - μ.real S.val}
  have h0 : 0 ∈ D := ⟨S,Set.Subset.rfl,(sub_self _).symm⟩
  have hb : BddAbove D := by
    refine ⟨r-μ.real S.val,?_⟩
    rintro _ ⟨U,_,rfl⟩
    exact sub_le_sub U.property.2.2 le_rfl
  have hu (U : Choices μ A r) (hs : S.val ⊆ U.val) :=
    le_csSup hb (show μ.real U.val - μ.real S.val ∈ D from ⟨U,hs,rfl⟩)
  rcases (le_csSup hb h0).eq_or_lt with hz|hp
  · exact ⟨S,Set.Subset.rfl,fun U h => by linarith only [hz,hu U h]⟩
  obtain ⟨d,⟨T,ht,rfl⟩,hd⟩ := exists_lt_of_lt_csSup (show D.Nonempty from ⟨0,h0⟩)
    (half_lt_self hp)
  exact ⟨T,ht,fun U h => by linarith only [hd,hu U h]⟩
end Measured
end V2

#print axioms V2.Measured.tiny_subset
#print axioms V2.Measured.extend
end
end RegularityTowerHeight
