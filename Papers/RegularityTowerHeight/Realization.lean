import Papers.RegularityTowerHeight.Draw

/- L6. First refine the rational types to equal masses. Then sample
above the diagonal on this refinement, using its single global cut. -/
namespace RegularityTowerHeight
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

def realize (a : Cell n → Bool) : SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ a (i,j) = true) ∨ (j < i ∧ a (j,i) = true)
  symm := fun _ _ h => h.symm
  loopless := ⟨fun i h => by simp at h⟩

theorem entry_identity (D : Table n) (hsym : ∀ i j, D i j = D j i)
    (a : Cell n → Bool) (i j : Fin n) :
    D i j - adjEntry (realize a) i j =
    upper D i j (a (i,j)) + upper D j i (a (j,i)) + (if i = j then D i i else 0) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [adjEntry,realize,upper,bit,h,h.ne,not_lt.mpr h.le]
  · simp [adjEntry,realize,upper]
  · simp [adjEntry,realize,upper,bit,h,h.ne',not_lt.mpr h.le,hsym i j]

theorem diagonal_error (D : Table n) (hd : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    (s t : Finset (Fin n)) :
    |∑ i ∈ s, ∑ j ∈ t, (if i = j then D i i else 0)| ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ i ∈ s, |∑ j ∈ t, (if i = j then D i i else 0)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, (1 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ t
      · simpa [hi, abs_of_nonneg (hd i i).1] using (hd i i).2
      · simp [hi]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (show s.card ≤ n by simpa using card_le_univ s)

/-- Uniform in the input matrix. No rationality is needed for entries.
The conclusion is simultaneous in all fractional tests. -/
theorem simple_approximation (D : Table n) (hsym : ∀ i j, D i j = D j i)
    (hd : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    {ξ : ℝ} (hξ : 0 < ξ) (hsmall : ξ ≤ 1) (hn : 1 ≤ (n : ℝ)) (hbig : 192 < ξ^2*n) :
    ∃ G : SimpleGraph (Fin n), Close D (adjEntry G) ξ := by
  obtain ⟨a,h⟩ := upper_choice D hd hξ hsmall hn hbig
  refine ⟨realize a,close_of_rectangles ?_⟩
  intro s t
  have hh := abs_lt.mp (h s t)
  have hh' := abs_lt.mp (h t s)
  have hd' := abs_le.mp (diagonal_error D hd s t)
  have hpay : 2*(n : ℝ) ≤ ξ * (n : ℝ)^2 := by
    have hlin : 2 ≤ ξ * n := by
      nlinarith only [hbig, mul_le_mul_of_nonneg_right
        (show ξ^2 ≤ ξ by nlinarith) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith only [mul_le_mul_of_nonneg_right hlin (Nat.cast_nonneg n)]
  simp_rw [entry_identity D hsym a, sum_add_distrib]
  have heq : (∑ i ∈ s, ∑ j ∈ t, upper D j i (a (j,i))) =
      ∑ j ∈ t, ∑ i ∈ s, upper D j i (a (j,i)) := sum_comm
  rw [heq,abs_le]
  constructor <;> linarith only [hh.1,hh.2,hh'.1,hh'.2,hd'.1,hd'.2,hpay]

/-- A supply of obstructions only along multiples of a positive integer
is sufficient. The uniform refinements may vary with n. -/
theorem lower_of_multiples {ε : ℝ} {M d : ℕ} (he : 0 < ε) (he' : 50 * ε ≤ 1)
    (hM : 0 < M) (hd : 0 < d)
    (obstruct : ∀ n : ℕ, d ∣ n → 0 < n →
      ∃ D : Table n, (∀ i j, D i j = D j i) ∧ (∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) ∧
        ∀ P, Regular D (50*ε) P → M < P.parts.card) :
    M < R ε he := by
  let ξ := min (1 : ℝ) (ε^4 / (100 * (M : ℝ)^2))
  have hξ : 0 < ξ := by unfold ξ; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (max (192/ξ^2)
    (max ((M : ℝ)*(2/ε+1)) (⌈ε⁻¹⌉₊ : ℝ)))
  let n := d*k
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Nat.le_mul_of_pos_left k hd)
  obtain ⟨hbig,hh⟩ := max_lt_iff.mp (hk.trans_le hkn)
  obtain ⟨hn,hmin⟩ := max_lt_iff.mp hh
  have hn₀ : ⌈ε⁻¹⌉₊ ≤ n := by exact_mod_cast hmin.le
  have hn' := (Nat.ceil_pos.mpr (inv_pos.mpr he)).trans_le hn₀
  obtain ⟨D,hs,hD,hobs⟩ := obstruct n (dvd_mul_right d k) hn'
  obtain ⟨G,hG⟩ := simple_approximation D hs hD hξ (min_le_left _ _)
    (by exact_mod_cast (show 1 ≤ n from hn')) (by
      rw [mul_comm]
      exact (div_lt_iff₀ (by positivity : 0 < ξ^2)).mp hbig)
  exact transfer_obstruction he he' hn₀ hn.le hG (min_le_right _ _) hobs

#print axioms simple_approximation
#print axioms lower_of_multiples
end
end RegularityTowerHeight
