import Papers.RegularityTowerHeight.Colours
import Papers.RegularityTowerHeight.ShoreQuadratic

/- v2 §5.1. Complete the real quotas by spreading the residual law over spare colours. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {J I : Type*} [Fintype J] [Fintype I]
    {p : J → ℝ} {K : J → I → ℝ}

theorem replicas (hp : Law p) (hk : ∀ j, Law (K j)) (m : ℕ) :
    ∃ H : Colour m p → I → ℝ, (∀ s, Law (H s)) ∧
      (∀ s : Pure m p, H (.inl s) = K s.1) ∧
      ∀ i, ∑ s, H s i = m * volume p (fun j => K j i) := by
  let R := fun i => m * volume p (fun j => K j i) - ∑ s : Pure m p, K s.1 i
  have hr (i : I) : 0 ≤ R i :=
    sub_nonneg.mpr (pure_sum hp m (fun j => K j i) fun j => (hk j).pos i)
  have hs : ∑ i, R i = (spare m p:ℝ) := by
    unfold R
    rw [sum_sub_distrib,← mul_sum,← vol_sum p (fun i j => K j i),sum_comm]
    simp_rw [fun s => (hk s).total]
    rw [hp.const,mul_one,sum_const,card_univ,nsmul_eq_mul,mul_one,spare,
      Nat.cast_sub (pure_count hp m)]
  let D := fun i => R i / (spare m p:ℝ)
  let H : Colour m p → I → ℝ := Sum.elim (fun s => K s.1) (fun _ => D)
  refine ⟨H,?_,fun _ => rfl,?_⟩
  · rintro (s|s)
    · exact hk s.1
    have hn : (0:ℝ) < spare m p := by exact_mod_cast (Nat.zero_le _).trans_lt s.isLt
    refine ⟨fun i => div_nonneg (hr i) hn.le,?_⟩
    change ∑ i, R i / (spare m p:ℝ) = 1
    rw [← sum_div,hs,div_self hn.ne']
  intro i
  rw [Fintype.sum_sum_type]
  change (∑ s : Pure m p, K s.1 i) + (∑ _s : Fin (spare m p), D i) = _
  have he := restore (show 0 ≤ R i ∧ R i ≤ (spare m p:ℝ) from
    ⟨hr i,(single_le_sum (fun j _ => hr j) (mem_univ i)).trans_eq hs⟩)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold D
  rw [he]
  unfold R
  ring
end Measured
end V2

#print axioms V2.Measured.replicas
end
end RegularityTowerHeight
