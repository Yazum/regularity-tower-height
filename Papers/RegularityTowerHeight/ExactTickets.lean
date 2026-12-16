import Papers.RegularityTowerHeight.TicketMean
import Papers.RegularityTowerHeight.ShoreCompress
import Papers.RegularityTowerHeight.SeatCost

/- v2 §5.1. Compress the auxiliary coordinates into conditional laws centred at the true density. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
open ProbabilityTheory (uniformOn uniformOn_univ)
variable {Z U : Type*} {l : ℕ} [MeasurableSpace Z] [MeasurableSpace U]
    [NeZero l] {μ : Measure Z} {ν : Measure U}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {π : Z → (Fin l)} {obs : U → (Fin l)}
    {W : (Fin l) × (Fin l) → ℝ} {p : Params} {k : ℕ}

theorem measured_tickets (hπ : Visible π) (hobs : Visible obs)
    (ht : ∀ x, lump μ π Set.univ x = uniform (Fin l) x)
    (hs : ∀ y, lump ν obs Set.univ y = uniform (Fin l) y)
    (hW : Bounded W) (hu : 0 < p.u) (hv : 0 < p.v)
    {m n : ℕ} (hm : m ≤ k) (hn : n ≤ k)
    {P : Partition Z m} {Q : Partition U n}
    (h : fracWeight μ ν (pull W π obs) p P Q ≤ p.b) :
    ∃ (J I : Type) (_fj : Fintype J) (_fi : Fintype I) (s : J → ℝ) (t : I → ℝ)
      (K : J → Fin l → ℝ) (D : I → Fin l → ℝ),
    Fintype.card J ≤ k ∧ Fintype.card I ≤ k ∧ Mixture s K ∧ Mixture t D ∧
      weightBad W p.u p.v p.ε s t K D ≤ p.b := by
  refine ⟨Fin m,Fin n,inferInstance,inferInstance,_,_,_,_,by simpa using hm,by simpa using hn,
    ticket_mixture hπ ht P,ticket_mixture hobs hs Q,le_trans ?_ h⟩
  unfold weightBad RegularityTowerHeight.volume fracWeight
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
    rw [irregular,if_pos (ticket_regular hπ hobs (P.measurable i) (Q.measurable j) hW hu hv h0 hr),mul_zero]
  next =>
    unfold irregular
    split
    · rw [mul_zero];exact hh
    · rw [mul_one]

theorem exact_tickets (h : KernelBound.{0,0} p k) (hu : 0 < p.u) (hv : 0 < p.v)
    (hw : Bounded W) :
    ∃ (J I : Type) (_fj : Fintype J) (_fi : Fintype I) (s : J → ℝ) (t : I → ℝ)
      (K : J → Fin l → ℝ) (D : I → Fin l → ℝ),
    Fintype.card J ≤ k ∧ Fintype.card I ≤ k ∧ Mixture s K ∧ Mixture t D ∧
      weightBad W p.u p.v p.ε s t K D ≤ p.b := by
  letI : MeasurableSpace (Fin l) := ⊤
  letI : MeasurableSingletonClass (Fin l) := ⟨fun _ => trivial⟩
  obtain ⟨m,hm,n,hn,P,Q,hb⟩ := h (Fin l) (Fin l) (uniformOn Set.univ) (uniformOn Set.univ) W
    ⟨measurable_of_countable W,hw⟩
  exact measured_tickets vis_aux vis_aux lump_unif lump_unif hw hu hv hm hn (P := P) (Q := Q) hb
end Measured
end V2

#print axioms V2.Measured.measured_tickets
#print axioms V2.Measured.exact_tickets
end
end RegularityTowerHeight
