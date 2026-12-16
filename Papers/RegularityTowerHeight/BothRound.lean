import Papers.RegularityTowerHeight.Halve
import Papers.RegularityTowerHeight.ExactTickets
import Papers.RegularityTowerHeight.OrderCeiling

/- v2 §§2.2, 5.1. Equal class counts on every admissible order. Equal indices have no exemption. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {p : Params} {h n : ℕ}

theorem round_both (hδ : 0 < p.lo) (hs : p.hi ≤ 1)
    (hh : 5 ≤ tower h) (ht : 1000 ≤ p.lo^3 * tower h)
    (hc : KernelBound.{0,0} p (tower h))
    (hn : tower (h+11) ≤ n) (G : Fin n → Fin n → Bool) :
    ∃ P Q : Cells (Fin n), P.IsEquipartition ∧ Q.IsEquipartition ∧
      P.parts.card = Q.parts.card ∧ ⌈p.b⁻¹⌉₊ ≤ P.parts.card ∧
      P.parts.card ≤ tower (h+11) ∧
      ((faults (matrix G) p.u p.v (2*p.ε) P Q).card:ℝ) ≤
        2*p.b*P.parts.card*Q.parts.card := by
  letI : NeZero n := ⟨((Nat.zero_le _).trans_lt ((tower_lower _).trans_le hn)).ne'⟩
  obtain ⟨hu,hv,hb,he⟩ := params_bounds p
  have h1 := hu.1.trans (hu.2.trans hs)
  obtain ⟨J,I,fj,fi,s,t,K,D,hj,hi,hK,hD,hE⟩ :=
    exact_tickets hc (hδ.trans_le hu.1) (hδ.trans_le hv.1) (matrix_bounds G)
  obtain ⟨hm,hk,hb'⟩ := quota_bounds (by omega : 0 < tower h) hδ hb.1
  obtain ⟨R⟩ := rounding (matrix_bounds G) hm hδ h1 (order_ceiling hδ h1 hh ht hn)
  obtain ⟨P⟩ := R.make hδ hK
  obtain ⟨Q⟩ := R.make hδ hD
  have hsize := (quota_ceiling hδ h1 hh ht).trans
    (tower_mono (show h+2 ≤ h+11 by omega))
  refine ⟨P.cells,Q.cells,P.equi,Q.equi,P.count.trans Q.count.symm,
    hb'.trans_eq P.count.symm,P.count.le.trans hsize,?_⟩
  rw [P.count,Q.count]
  exact R.count hδ hu.1 hv.1 he.1 hb.1 hk hK hD hj hi hE P Q

theorem finite_bound (hp : p.small (1/1000)) :
    FiniteBound p (tower (7*rounds (halve p)+11)) := by
  obtain ⟨hu,hv,hb,he⟩ := params_bounds p
  have hu' := hp.1.trans_le hu.1
  have hv' := hp.1.trans_le hv.1
  have hb' := hp.1.trans_le hb.1
  have he' := hp.1.trans_le he.1
  have hq := halve_small hp
  have hs : (halve p).hi ≤ 1/10 := (halve_bounds hp.1).2.2.trans (hp.2.1.trans (by norm_num))
  obtain ⟨hh,ht,_⟩ := half_budget hp
  apply finite_of_large hu' hv' he' hb'
  intro l hn G
  obtain ⟨P,Q,hP,hQ,hc,hmin,hmax,hfault⟩ := round_both hq.1 hq.2.1 hh ht
    (kernel_upper hq hs) hn G
  have hm := Nat.ceil_mono (inv_anti₀ (show 0 < (halve p).b from hq.1.trans_le
    (params_bounds _).2.2.1.1) (by change p.b/2 ≤ p.b;linarith))
  refine ⟨P,Q,hP,hQ,hc,hm.trans hmin,hmax,?_⟩
  have hl : failures G p P Q ⊆ faults (matrix G) (halve p).u (halve p).v (2*(halve p).ε) P Q := by
    intro z hz
    refine mem_filter.mpr ⟨(mem_filter.mp hz).1,fun hok => (mem_filter.mp hz).2 ?_⟩
    exact hok.weaken (by change p.u/2 ≤ p.u;linarith)
      (by change p.v/2 ≤ p.v;linarith) (by change 2*(p.ε/2) ≤ p.ε;linarith)
  unfold countOK
  exact (Nat.cast_le.mpr (card_le_card hl)).trans (hfault.trans_eq (by unfold halve;dsimp;ring))

theorem finite_upper : UpperBound FiniteBound := by
  apply upper_of_tower
  intro p hp
  exact ⟨_,finite_bound hp,(half_budget hp).2.2⟩
end Measured
end V2

#print axioms V2.Measured.round_both
#print axioms V2.Measured.finite_bound
#print axioms V2.Measured.finite_upper
end
end RegularityTowerHeight
