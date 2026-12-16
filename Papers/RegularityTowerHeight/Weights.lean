import Papers.RegularityTowerHeight.Independent
import Mathlib.Data.Fintype.Sum

/- U2. Exact multiplicities, zero padding and normalization of the dyadic weights. -/
namespace RegularityTowerHeight
open Finset
noncomputable section

def copies (L r j : ℕ) := L / (r * 2^j)
def rawTotal (L r : ℕ) := ∑ j : Fin r, copies L r j * 2^j.val
def occupied (L r : ℕ) := ∑ j : Fin r, copies L r j
abbrev Slot (L r : ℕ) := ((j : Fin r) × Fin (copies L r j)) ⊕ Fin (L - occupied L r)

theorem copies_upper (L r j : ℕ) : copies L r j * 2^j * r ≤ L := by
  rw [mul_assoc,mul_comm (2^j)]
  exact Nat.div_mul_le_self _ _

theorem copies_lower {r : ℕ} (hr : 0 < r) (L j : ℕ) :
    L ≤ (copies L r j * 2^j + 2^j) * r := by
  have h : L / (r * 2^j) < copies L r j + 1 := Nat.lt_succ_self _
  have h' := (Nat.div_lt_iff_lt_mul (by positivity : 0 < r * 2^j)).mp h
  exact h'.le.trans_eq (by ring)

theorem dyadic_count (r : ℕ) : (∑ j : Fin r, 2^j.val) + 1 = (2 : ℕ)^r := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (2:ℕ)^i)]
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ,pow_succ]; omega

theorem raw_bounds {r : ℕ} (hr : 0 < r) (L : ℕ) :
    rawTotal L r ≤ L ∧ L ≤ rawTotal L r + 2^r := by
  have hs : ∑ _ : Fin r, L = L*r := by
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
  constructor
  · apply le_of_mul_le_mul_right _ hr
    unfold rawTotal
    rw [← hs,sum_mul]
    exact sum_le_sum fun j _ => copies_upper _ _ _
  · have hl := sum_le_sum (s := (univ : Finset (Fin r))) (fun j _ => copies_lower hr L j)
    rw [hs,← sum_mul,sum_add_distrib] at hl
    have hh : L ≤ rawTotal L r + ∑ j : Fin r, (2:ℕ)^j.val :=
      le_of_mul_le_mul_right hl hr
    have he := dyadic_count r
    omega

theorem slot_card {r : ℕ} (hr : 0 < r) (L : ℕ) : Fintype.card (Slot L r) = L := by
  have ho : occupied L r ≤ rawTotal L r :=
    sum_le_sum fun j _ => Nat.le_mul_of_pos_right _ (by positivity)
  have h := ho.trans (raw_bounds hr L).1
  simp only [Slot,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
  exact Nat.add_sub_of_le h

def slotWeight {L r : ℕ} (b : ℝ) (i : Slot L r) :=
  match i with
  | .inl t => level b t.1
  | .inr _ => 0

theorem slot_level {L r : ℕ} (b : ℝ) (i : Slot L r) : InLevels r b (slotWeight b i) := by
  cases i with
  | inl t => exact Or.inr ⟨t.1,rfl⟩
  | inr _ => exact Or.inl rfl

theorem sum_slot (L r : ℕ) (b : ℝ) :
    ∑ i : Slot L r, slotWeight b i = b * rawTotal L r := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [slotWeight,level,sum_const_zero,add_zero,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,rawTotal,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem slot_charge {b : ℝ} (hb : 0 < b) (L r : ℕ) (j : Fin r) :
    ∑ i : Slot L r, charge b (slotWeight b i) j = copies L r j * level b j := by
  have aux (k : Fin r) : charge b (level b k) j = if k = j then level b j else 0 := by
    have he : level b k = level b j ↔ k = j := by
      unfold level
      rw [mul_right_inj' hb.ne', (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective.eq_iff,
        Fin.val_inj]
    unfold charge
    by_cases h : k = j
    · subst k; simp
    · rw [if_neg (he.not.mpr h),if_neg h]
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  have hz : charge b 0 j = 0 := by simp [charge]
  simp only [slotWeight,hz,aux,sum_const_zero,add_zero,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]

theorem slot_law {L r : ℕ} (hr : 0 < r) (hL : 2 * 2^r ≤ L) :
    ∃ b : ℝ, 0 < b ∧ (L : ℝ)⁻¹ ≤ b ∧
      (∑ i : Slot L r, slotWeight b i) = 1 ∧
      ∀ j : Fin r, ∑ i : Slot L r, charge b (slotWeight b i) j ≤ 2 / (r : ℝ) := by
  obtain ⟨hu,hl⟩ := raw_bounds hr L
  have hp : 0 < 2^r := by positivity
  have hm : 0 < (rawTotal L r : ℝ) := by exact_mod_cast (show 0 < rawTotal L r by omega)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨(rawTotal L r : ℝ)⁻¹,inv_pos.mpr hm,?_,?_,?_⟩
  · exact inv_anti₀ hm (by exact_mod_cast hu)
  · rw [sum_slot,inv_mul_cancel₀ hm.ne']
  · intro j
    rw [slot_charge (inv_pos.mpr hm),level]
    have h : (copies L r j : ℝ)*2^j.val*r ≤ 2*(rawTotal L r : ℝ) := by
      exact_mod_cast (copies_upper L r j).trans (show L ≤ 2*rawTotal L r by omega)
    field_simp
    linarith only [h]

#print axioms slot_law
end
end RegularityTowerHeight
