import Papers.RegularityTowerHeight.Deviation

/- v2 (3.12). Normalized fractional row probes against arbitrary column tails. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y : Type*} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
  {a ε : ℝ} {W : X × Y → ℝ}

def normalized (u : X → ℝ) (x : X) := u x / ∑ z, u z

theorem normalized_law {u : X → ℝ} (hu : ∀ x, 0 ≤ u x) (ht : 0 < ∑ x, u x) :
    Law (normalized u) := by
  refine ⟨fun x => div_nonneg (hu x) ht.le,?_⟩
  rw [show (∑ x, normalized u x) = (∑ x, u x) / ∑ x, u x by
    unfold normalized;rw [sum_div]]
  exact div_self ht.ne'

theorem full_average {u : X → ℝ} (hu : ∀ x, 0 ≤ u x) (F : X → ℝ) :
    (∑ x, u x) * volume (normalized u) F = volume u F := by
  unfold volume
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : (∑ z, u z) = 0
  · have hx := le_antisymm ((single_le_sum (s := univ) (fun z _ => hu z)
      (mem_univ x)).trans_eq h) (hu x)
    rw [h,hx,zero_mul,zero_mul]
  rw [← mul_assoc,normalized,mul_div_cancel₀ _ h]

def testAverage (W : X × Y → ℝ) (u : X → ℝ) (y : Y) :=
  volume (normalized u) (fun x => W (x,y))

theorem test_center (hr : Room W a a ε μ ν) (hn : Law ν) (ha : 0 < a) :
    ∃ c, ∀ u : X → ℝ, Submass μ a u → ∀ F : Y → Prop, a ≤ event ν F →
      |volume (givenEvent ν F) (testAverage W u) - c| ≤ ε := by
  obtain ⟨c,_,h⟩ := hr
  refine ⟨c,fun u hu F hf => ?_⟩
  let v := fun y => ν y * flag (F y)
  have hv : Submass ν a v :=
    ⟨fun y => ⟨mul_nonneg (hn.pos y) (flag_bounds _).1,
      mul_le_of_le_one_right (hn.pos y) (flag_bounds _).2⟩,hf⟩
  have hm := normalized_law (fun i => (hu.1 i).1) (ha.trans_le hu.2)
  have ht := h u v hu hv
  have he : volume (tensor u v) (fun z => W z - c) =
      ((∑ x, u x)*(∑ y, v y)) * (volume (givenEvent ν F) (testAverage W u) - c) := by
    rw [vol_product,vol_comm u v]
    have hv' := given_law hn (ha.trans_le hf)
    conv_rhs =>
      rw [← hv'.const c,← vol_sub,mul_assoc]
    change _ = (∑ x, u x) * ((∑ y, v y) * volume (normalized v)
      (fun y => testAverage W u y - c))
    rw [full_average (fun i => (hv.1 i).1),← vol_smul]
    refine congrArg (volume v) (funext fun y => ?_)
    simp only [testAverage]
    rw [← hm.const c,← vol_sub,full_average (fun i => (hu.1 i).1)]
    simp only [hm.const]
  have hp := mul_pos (ha.trans_le hu.2) (ha.trans_le hv.2)
  rw [he,abs_mul,abs_of_pos hp,mul_comm ε] at ht
  exact le_of_mul_le_mul_left ht hp
end V2

#print axioms V2.normalized_law
#print axioms V2.full_average
#print axioms V2.test_center
end
end RegularityTowerHeight
