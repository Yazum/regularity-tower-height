import Mathlib.Probability.UniformOn
import Papers.RegularityTowerHeight.ShoreJoint

/- §5.1. Return from enlarged finite probability spaces to mixtures on the given vertices. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores
open scoped unitInterval
open ProbabilityTheory (uniformOn uniformOn_univ)
variable {Z U : Type*} {X Y : Type} [MeasurableSpace Z] [MeasurableSpace U]
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {μ : Measure Z} {ν : Measure U}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {π : Z → X} {obs : U → Y}
    {W : X × Y → ℝ} {p : Params} {k : ℕ}

theorem compress (hπ : Visible π) (hobs : Visible obs)
    (ht : ∀ x, lump μ π Set.univ x = uniform X x)
    (hs : ∀ y, lump ν obs Set.univ y = uniform Y y)
    (hW : Bounded W) (hu : 0 < p.u) (hv : 0 < p.v)
    {m n : ℕ} (hm : m ≤ k) (hn : n ≤ k)
    {P : Partition Z m} {Q : Partition U n}
    (h : fracWeight μ ν (pull W π obs) p P Q ≤ p.b) :
    RectMixed W p.u p.v p.b p.ε k := by
  refine ⟨Fin m,Fin n,inferInstance,inferInstance,_,_,_,_,by simpa using hm,by simpa using hn,
    ticket_mixture hπ ht P,ticket_mixture hobs hs Q,le_trans ?_ h⟩
  unfold expense RegularityTowerHeight.volume fracWeight
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  dsimp only
  rw [← mul_assoc]
  have hh : 0 ≤ μ.real (P.cell i) * ν.real (Q.cell j) :=
    mul_nonneg measureReal_nonneg measureReal_nonneg
  rcases hh.eq_or_lt with h0 | h0
  · simp only [← h0,zero_mul,ite_self,le_refl]
  split
  next hr =>
    rw [loss,if_pos (ticket_room hπ hobs (P.measurable i) (Q.measurable j) hW hu hv h0 hr),mul_zero]
  next =>
    unfold loss
    split
    · rw [mul_zero];exact hh
    · rw [mul_one]

variable [MeasurableSpace X] [MeasurableSingletonClass X]

omit [Fintype X] [Nonempty X] in
theorem vis_aux : Visible (Prod.fst : X × I → X) :=
  fun x => measurable_fst (measurableSet_singleton x)

omit [Nonempty X] in
theorem lump_unif (x : X) :
    lump (enlarged (uniformOn (Set.univ : Set X))) Prod.fst Set.univ x = uniform X x := by
  have he : fibre (Prod.fst : X × I → X) Set.univ x =
      {x} ×ˢ (Set.univ : Set I) := by ext z; simp [fibre]
  rw [lump,he,measureReal_def,enlarged,Measure.prod_prod,measure_univ,mul_one,
    uniformOn_univ,Measure.count_singleton,ENNReal.toReal_div,ENNReal.toReal_one,
    ENNReal.toReal_natCast,one_div]
  rfl

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

theorem mixed_of_kernel (h : KernelBound.{0,0} p k) (hu : 0 < p.u) (hv : 0 < p.v)
    (hw : Bounded W) : RectMixed W p.u p.v p.b p.ε k := by
  obtain ⟨m,hm,n,hn,P,Q,hb⟩ := h X Y (uniformOn Set.univ) (uniformOn Set.univ) W
    ⟨measurable_of_countable W,hw⟩
  exact compress vis_aux vis_aux lump_unif lump_unif hw hu hv hm hn (P := P) (Q := Q) hb

end Shores

#print axioms Shores.compress
#print axioms Shores.lump_unif
#print axioms Shores.mixed_of_kernel
end
end RegularityTowerHeight
