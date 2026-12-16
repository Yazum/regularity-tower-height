import Papers.RegularityTowerHeight.LocalCertificate

/- §3.1, lem:init. Separate zero and one rows to bound the absolute deviation from each center. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : X → ℝ} {ν : Y → ℝ} {W : X × Y → ℝ} {c b : ℝ}
    {r f : X → ℝ} {g : Y → ℝ}

theorem Bounded.prod {Z : Type*} {u v : Z → ℝ}
    (hu : Bounded u) (hv : Bounded v) : Bounded (fun z => u z * v z) :=
  fun _ => ⟨mul_nonneg (hu _).1 (hv _).1,
    (mul_le_of_le_one_right (hu _).1 (hv _).2).trans (hu _).2⟩

theorem Bounded.complement {Z : Type*} {u : Z → ℝ}
    (hu : Bounded u) : Bounded (fun z => 1 - u z) :=
  fun _ => ⟨sub_nonneg.mpr (hu _).2,sub_le_self _ (hu _).1⟩

theorem bit_error (hr : Bounded r) (hg : Bounded g) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (hw : ∀ x y, r x ≠ 0 → g y ≠ 0 → W (x,y) = f x)
    (hc : 0 ≤ c ∧ c ≤ 1) (h : CutBound μ ν W c b) :
    volume μ (fun x => r x * (volume ν g * |f x - c|)) ≤ 2*b := by
  let u := fun x => r x * f x
  let v := fun x => r x * (1-f x)
  let D := fun z => W z - c
  have hb : Bounded f := by intro x;rcases hf x with hx | hx <;> rw [hx] <;> norm_num
  have hu := abs_le.mp (h u g (hr.prod hb) hg)
  have hv := abs_le.mp (h v g (hr.prod hb.complement) hg)
  have he : volume μ (fun x => r x * (volume ν g * |f x - c|)) =
      integral₂ μ ν D u g - integral₂ μ ν D v g := by
    simp only [volume,integral₂,dot,Fintype.sum_prod_type,← sum_sub_distrib,sum_mul,mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [tensor,D,u,v]
    by_cases hr' : r x = 0
    · simp [hr']
    by_cases hg' : g y = 0
    · simp [hg']
    rw [hw x y hr' hg']
    rcases hf x with h0 | h1
    · rw [h0,zero_sub,abs_neg,abs_of_nonneg hc.1]
      ring
    · rw [h1,abs_of_nonneg (sub_nonneg.mpr hc.2)]
      ring
  rw [he]
  unfold D
  linarith only [hu,hv]

#print axioms bit_error
end
end RegularityTowerHeight
