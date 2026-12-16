import Papers.RegularityTowerHeight.ScaleFamily

/- v2 §4.1. Include the least scale and every doubled scale up to and including one. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Real
variable {x y : ℝ}

theorem first_above (hx : 0 < x) (y : ℝ) (hy : x ≤ y) :
    ∃ k : ℕ, x * 2^k ≤ y ∧ y < x * 2^(k+1) := by
  have hex : ∃ j : ℕ, y < x * 2^j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (y/x) (by norm_num : (1:ℝ) < 2)
    exact ⟨j,by rw [mul_comm]; exact (div_lt_iff₀ hx).mp hj⟩
  have hn := Nat.find_spec hex
  have h : Nat.find hex ≠ 0 := by
    intro h
    rw [h,pow_zero,mul_one] at hn
    exact hn.not_ge hy
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [hk] at hn
  exact ⟨k,le_of_not_gt (Nat.find_min hex (by omega : k < Nat.find hex)),hn⟩

theorem make_scales {τ : ℝ} (ht : 0 < τ) (ht' : charge*τ ≤ 1) :
    ∃ D : Scales τ, ∃ k : ℕ, D.r = k+2 ∧ charge*τ*2^k ≤ 1 ∧
      1 < charge*τ*2^(k+1) ∧ (∃ j : Fin D.r, j.val = 0 ∧ D.q j = τ) ∧
      ∀ j : Fin D.r, j.val ≠ 0 → D.q j = charge*τ*2^(j.val-1) := by
  let x := charge*τ
  have hx : 0 < x := by unfold x charge; positivity
  have hx' : τ ≤ x := by unfold x charge;linarith
  obtain ⟨k,hk,hk'⟩ := first_above hx 1 ht'
  let q : Fin (k+2) → ℝ := fun j => if j.val = 0 then τ else x*2^(j.val-1)
  have hr (j : Fin (k+2)) : q j = τ ∨ charge*τ ≤ q j := by
    unfold q
    split
    · exact Or.inl rfl
    exact Or.inr (le_mul_of_one_le_right hx.le (one_le_pow₀ (by norm_num)))
  have hu (j : Fin (k+2)) : q j ≤ 1 := by
    unfold q
    split
    · exact hx'.trans ht'
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : j.val-1 ≤ k)) hx.le).trans hk
  have hc (y : ℝ) (h : charge*τ ≤ y) (h' : y ≤ 1) :
      ∃ j, q j ≤ y ∧ y < 2 * q j ∧ charge*τ ≤ q j := by
    obtain ⟨l,hl,hl'⟩ := first_above hx y h
    have hle : l ≤ k := by
      by_contra! hh
      exact hk'.not_ge ((mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh) hx.le).trans (hl.trans h'))
    refine ⟨⟨l+1,by omega⟩,?_⟩
    simp only [q,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
    rw [pow_succ] at hl'
    exact ⟨hl,by linarith only [hl'],le_mul_of_one_le_right hx.le (one_le_pow₀ (by norm_num))⟩
  refine ⟨⟨ht,k+2,q,⟨0,rfl⟩,hr,hu,hc⟩,k,rfl,hk,hk',⟨0,rfl,rfl⟩,?_⟩
  intro j hj
  exact if_neg hj
end V2

#print axioms V2.first_above
#print axioms V2.make_scales
end
end RegularityTowerHeight
