import Papers.RegularityTowerHeight.WordTable

/- §3.1. Logarithmic initial code length, using the constant-weight construction. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
open Real
variable {n : ℕ} {J : Type*}

theorem word_distance (T : WordTable J n (1/2) (1/2)) {i j : J} (hne : i ≠ j) :
    (n:ℝ)/4 ≤ ∑ x, |T.entry i x - T.entry j x| := by
  have he (x : Fin n) : |T.entry i x - T.entry j x| =
      T.entry i x + T.entry j x - 2*(T.entry i x*T.entry j x) := by
    unfold WordTable.entry
    split_ifs <;> norm_num
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,T.entry_sum,T.entry_prod]
  linarith only [T.cross i j hne]

theorem initial_words (J : Type*) [Fintype J] :
    ∃ ℓ : ℕ, 0 < ℓ ∧ (ℓ:ℝ) ≤ 8194 * (log (Fintype.card J+1) + 1) ∧
    ∃ T : WordTable J ℓ (1/2) (1/2),
      ∀ i j, i ≠ j → (ℓ:ℝ)/4 ≤ ∑ x, |T.entry i x - T.entry j x| := by
  let x : ℝ := Fintype.card J + 1
  have hx : 1 ≤ x := by unfold x; simp
  have hl := Real.log_nonneg hx
  let k := ⌈4096 * (log x + 1)⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have h₁ : 4096 * (log x + 1) ≤ k := Nat.le_ceil _
  have h₂ : (k:ℝ) < 4096 * (log x + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
  have he : x < exp (((2*k:ℕ):ℝ)*((1/2)*(1/2)^2/8)^2) := by
    rw [← log_lt_iff_lt_exp (by linarith : 0 < x)]
    push_cast
    linarith only [hl,h₁]
  obtain ⟨T⟩ := word_table (n := 2*k) (J := J) (p := 1/2) (ζ := 1/2) (k := k)
    (by push_cast;ring) (by norm_num) le_rfl (by norm_num) (by norm_num) he
  exact ⟨2*k,by positivity,by push_cast;change 2*(k:ℝ) ≤ 8194*(log x + 1);linarith,
    T,fun _ _ => word_distance T⟩

#print axioms word_distance
#print axioms initial_words
end
end RegularityTowerHeight
