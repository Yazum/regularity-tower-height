import Papers.RegularityTowerHeight.ShoreCompress
import Papers.RegularityTowerHeight.ShoreScale

/- Theorem 1.2, upper bounds for the two least uniform limits. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores
variable {p : Params}

theorem all_orders (h : p.small (1/1000)) :
    FiniteBound p (tower (startHeight p + 11)) := by
  have hp := h.mono (by norm_num : (1:ℝ)/1000 ≤ 1)
  have hq := shrink_small h
  obtain ⟨hu,hv,hb,he⟩ := params_bounds p
  have hu' := h.1.trans_le hu.1
  have hv' := h.1.trans_le hv.1
  have hm : ∀ n, 0 < n → ∀ G : Fin n → Fin n → Bool,
      RectMixed (matrix G) (p.u/4) (p.v/4) (p.b/12) (p.ε/4) (tower (startHeight p)) := by
    intro n hn G
    haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    obtain ⟨J,I,fj,fi,q,r,K,D,hJ,hI,hq',hr,hE⟩ := mixed_of_kernel
      (kernel_upper.{0,0} hq) (show 0 < p.u/4 by positivity)
      (show 0 < p.v/4 by positivity) (matrix_bounds G)
    have hl := tower_mono (show 7 * rounds (shrink p) ≤ startHeight p by
      unfold startHeight;omega)
    exact ⟨J,I,fj,fi,q,r,K,D,hJ.trans hl,hI.trans hl,hq',hr,hE⟩
  apply finite_of_large hu' hv' (h.1.trans_le he.1) (h.1.trans_le hb.1)
  intro n hn G
  obtain ⟨P,Q,hP,hQ,hmin,_,hmax,_,hs,hc⟩ := large_of_mixture h.1 hp.2.1
    (start_bounds h).1 (start_bounds h).2.1 hm true false n hn G
  exact ⟨P,Q,hP,hQ,hs rfl,hmin,hmax.trans (tower_mono (by omega)),hc⟩

def UpperBound (V : Params → ℕ → Prop) :=
  ∀ p : Params, p.small (1/1000) →
    ∃ M, V p M ∧ (∀ k, V p k → M ≤ k) ∧ (lgStar M : ℝ) ≤ 700000 * p.rate

theorem upper_of_tower {V : Params → ℕ → Prop}
    (h : ∀ q : Params, q.small (1/1000) → ∃ k, V q (tower k) ∧ (k:ℝ) ≤ 700000 * q.rate) :
    UpperBound V := by
  intro p hp
  obtain ⟨k,hk,ha⟩ := h p hp
  have hh : ∃ M, V p M := ⟨_,hk⟩
  exact ⟨Nat.find hh,Nat.find_spec hh,fun _ hv => Nat.find_min' hh hv,
    (Nat.cast_le.mpr ((lgStar_le_iff _ k).mpr (Nat.find_min' hh hk))).trans ha⟩

theorem finite_upper : UpperBound FiniteBound := by
  apply upper_of_tower
  intro p h
  exact ⟨_,all_orders h,by push_cast;exact (start_bounds h).2.2⟩

universe i j

theorem weighted_upper : UpperBound KernelBound.{i,j} := by
  apply upper_of_tower
  intro p h
  have hp := h.mono (by norm_num : (1:ℝ)/1000 ≤ 1)
  refine ⟨_,kernel_upper hp,?_⟩
  push_cast
  linarith only [(round_bounds hp).2,(rate_bounds hp).1]

end Shores

#print axioms Shores.all_orders
#print axioms Shores.finite_upper
#print axioms Shores.weighted_upper
end
end RegularityTowerHeight
