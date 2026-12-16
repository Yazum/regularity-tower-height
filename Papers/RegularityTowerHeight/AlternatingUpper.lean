import Papers.RegularityTowerHeight.Alternating
import Papers.RegularityTowerHeight.ColumnTower
import Papers.RegularityTowerHeight.ShoreUpper

/- v2 Theorem 1.2, weighted upper bound. Use exactly ceil(16 rate) trials. Transpose before testing. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {p : Params}

def cycles (p : Params) := ⌈16*p.rate⌉₊

theorem cycle_budget (h : p.small 1) (hv : p.v ≤ p.u) :
    0 < cycles p ∧ 1 ≤ (cycles p:ℝ)*increment p ∧
      rounds p + 4 + 6 + 6*cycles p ≤ 7*rounds p := by
  have hr := (rate_bounds h).1
  have ha : 16*p.rate ≤ cycles p := Nat.le_ceil _
  have hb : (cycles p:ℝ) < 16*p.rate+1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨Nat.ceil_pos.mpr (by linarith : 0 < 16*p.rate),?_,?_⟩
  · obtain ⟨hu,_,hb',he⟩ := params_bounds p
    have h0 := mul_pos (mul_pos (h.1.trans_le hb'.1) (pow_pos (h.1.trans_le he.1) 2))
      (h.1.trans_le hu.1)
    rw [Params.rate,max_eq_left hv,← mul_div_assoc,mul_one,div_le_iff₀ h0] at ha
    unfold increment
    linarith only [ha]
  · apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith only [hb,hr,(round_bounds h).1]

theorem stage_base (h : p.small 1) :
    5 ≤ tower (rounds p) ∧ 1000 ≤ p.lo^3 * tower (rounds p) := by
  obtain ⟨hu,_,_,_⟩ := params_bounds p
  have ha := pow_le_pow_of_le_one h.1.le (hu.1.trans (hu.2.trans h.2.1)) (by decide : 3 ≤ 5)
  exact ⟨tall h,by linarith only [top_budget h,mul_le_mul_of_nonneg_right ha (tower_top (rounds p)).le]⟩

universe i j

theorem large_rows (h : p.small 1) (hs : p.hi ≤ 1/10) (hv : p.v ≤ p.u) :
    Universal.{i,j} p (tower (7 * rounds p)) := by
  intro X Y a b μ ν im iv W hw hb
  obtain ⟨ht,hb',hc⟩ := cycle_budget h hv
  obtain ⟨hh,hd⟩ := stage_base h
  have he := stage_count h.1 hd hh
  obtain ⟨m,hm,n,hn,P,Q,hgood⟩ := start μ ν (W := W) ⟨hw,hb⟩ h.1 hs
    (hh.trans (tower_mono (Nat.le_add_right _ 4))) he (cycles p) ht hb'
  exact ⟨m,hm.trans (tower_mono hc),n,hn.trans (tower_mono hc),P,Q,hgood⟩

theorem set_upper (h : p.small 1) (hs : p.hi ≤ 1/10) :
    Universal.{i,j} p (tower (7 * rounds p)) := by
  rcases le_total p.v p.u with h1 | h1
  · exact large_rows h hs h1
  intro X Y a b μ ν im iv W hw hb
  have hf := Kernel.flip (W := W) ⟨hw,hb⟩
  have hs' : p.swap.hi ≤ 1/10 := by
    simpa only [Params.hi,Params.swap,max_comm p.v p.u] using hs
  have hr := large_rows.{j,i} (small_swap h) hs' h1
  rw [rounds_swap] at hr
  obtain ⟨m,hm,n,hn,P,Q,hq⟩ := hr Y X ν μ _ hf.meas hf.bounds
  rw [weight_swap] at hq
  exact ⟨n,hn,m,hm,Q,P,hq⟩

theorem kernel_upper (h : p.small 1) (hs : p.hi ≤ 1/10) :
    KernelBound.{i,j} p (tower (7 * rounds p)) := by
  intro X Y a b μ ν im iv W hw
  obtain ⟨m,hm,n,hn,P,Q,hq⟩ := set_upper.{i,j} h hs _ _ (enlarged μ) (enlarged ν)
    _ hw.lift_aux.meas hw.lift_aux.bounds
  exact ⟨m,hm,n,hn,P,Q,
    (hw.lift_aux.frac_weight (aux_divisible μ) (aux_divisible ν) P Q).trans hq⟩

theorem weighted_upper : UpperBound KernelBound.{i,j} := by
  apply upper_of_tower
  intro p h
  have hp := h.mono (by norm_num : (1:ℝ)/1000 ≤ 1)
  refine ⟨_,kernel_upper hp (by linarith only [h.2.1]),?_⟩
  push_cast
  linarith only [(round_bounds hp).2,(rate_bounds hp).1]
end Measured
end V2

#print axioms V2.Measured.cycle_budget
#print axioms V2.Measured.stage_base
#print axioms V2.Measured.large_rows
#print axioms V2.Measured.set_upper
#print axioms V2.Measured.kernel_upper
#print axioms V2.Measured.weighted_upper
end
end RegularityTowerHeight
