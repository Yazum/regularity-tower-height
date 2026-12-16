import Papers.RegularityTowerHeight.Paint
import Papers.RegularityTowerHeight.ExactReplicas

/- v2 §5.1. Allocate exactly μ_A(D)/m of each observed block. No rounding of a vertex count. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X I J : Type*} [MeasurableSpace X] [Fintype I] [Fintype J]
    {μ : Measure X} [IsProbabilityMeasure μ] {π : X → I} {p : J → ℝ} {K : J → I → ℝ}
    {m : ℕ}

structure EqualLabels (μ : Measure X) (J : Type*) (m : ℕ) where
  key : X → J
  visible : Visible key
  equal : ∀ j, μ.real {x | key x = j} = 1/m

theorem realize (h : Divisible μ) (hπ : Visible π) (hp : Law p) (hk : ∀ j, Law (K j))
    (hm : 0 < m) (hmarg : ∀ i, RegularityTowerHeight.volume p (fun j => K j i) =
      lump μ π Set.univ i) :
    ∃ E : EqualLabels μ (Colour m p) m, ∀ s : Pure m p,
      lump μ π {x | E.key x = Sum.inl s} = fun i => K s.1 i / m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  haveI : Nonempty (Colour m p) := Fintype.card_pos_iff.mp (by rw [colour_count hp];exact hm)
  obtain ⟨H,hH,he,ht⟩ := replicas hp hk m
  let w := fun s i => H s i / m
  have hw (s i) : 0 ≤ w s i := div_nonneg ((hH s).pos i) hm'.le
  have hsum i : ∑ s, w s i = lump μ π Set.univ i := by
    unfold w
    rw [← sum_div,ht,hmarg,mul_div_cancel_left₀ _ hm'.ne']
  obtain ⟨f,hf,hf'⟩ := paint h hπ hw hsum
  have hmass (s) : μ.real {x | f x = s} = 1/m := by
    rw [← label_size hπ _ (hf s),hf']
    unfold w
    rw [← sum_div,(hH s).total]
  refine ⟨⟨f,hf,hmass⟩,fun s => ?_⟩
  change lump μ π {x | f x = Sum.inl s} = _
  rw [hf']
  unfold w
  rw [he]

namespace EqualLabels
variable (E : EqualLabels μ J m)

omit [Fintype J] [IsProbabilityMeasure μ] in
def cells (e : Fin m ≃ J) : Partition X m where
  cell i := {x | E.key x = e i}
  measurable _ := E.visible _
  cover x := ⟨e.symm (E.key x), (e.apply_symm_apply _).symm,
    fun i h => e.injective ((show E.key x = e i from h).symm.trans (e.apply_symm_apply _).symm)⟩

omit [Fintype J] [IsProbabilityMeasure μ] in
theorem cells_mass (e : Fin m ≃ J) (i : Fin m) : μ.real ((E.cells e).cell i) = 1/m :=
  E.equal _
end EqualLabels
end Measured
end V2

#print axioms V2.Measured.realize
#print axioms V2.Measured.EqualLabels.cells_mass
end
end RegularityTowerHeight
