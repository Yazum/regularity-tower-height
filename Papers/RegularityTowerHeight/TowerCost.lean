import Papers.RegularityTowerHeight.Chain
import Papers.RegularityTowerHeight.Height

/- Explicit constant-height cost of a full refinement stage. -/
namespace RegularityTowerHeight
noncomputable section

theorem tower_mono : Monotone tower := monotone_nat_of_le_succ fun i => by
  rw [tower]
  exact Nat.lt_two_pow_self.le

theorem five_mul_le_pow {K : ℕ} (hK : 5 ≤ K) : 5*K ≤ 2^K := by
  induction K, hK using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [pow_succ]; omega

theorem cubic_tower {K : ℕ} (hK : 5 ≤ K) : 5*K^3 ≤ 2^(2^K) := by
  have h₁ : 5 ≤ 2^(2*K) := le_trans (by omega) (Nat.lt_two_pow_self.le)
  calc
    _ ≤ 2^(2*K) * (2^K)^3 :=
      Nat.mul_le_mul h₁ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2^(5*K) := by rw [← pow_mul,← pow_add]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (five_mul_le_pow hK)

theorem bound_algebra {k K u t : ℕ} (hk : k ≤ K) (hu : u ≤ K) (ht : t ≤ K) (hK : 5 ≤ K) :
    k * u^k * (factor k)^t ≤ 2^(2^(2^K)) := by
  have he : K < 2^K := Nat.lt_two_pow_self
  have hu' : u^k ≤ (2^K)^K :=
    (Nat.pow_le_pow_left (hu.trans he.le) _).trans (Nat.pow_le_pow_right (by positivity) hk)
  have hf : factor k ≤ 2^(2*K^2+K) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hk 2))
      (Nat.pow_le_pow_right (by decide) hk)
  have hf' : factor k ^ t ≤ (2^(2*K^2+K))^K :=
    (Nat.pow_le_pow_left hf _).trans (Nat.pow_le_pow_right (by positivity) ht)
  refine (Nat.mul_le_mul (Nat.mul_le_mul (hk.trans he.le) hu') hf').trans ?_
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ (cubic_tower hK)
  have h₂ : K ≤ K^2 := by nlinarith
  have h₃ : K^2 ≤ K^3 := by nlinarith
  nlinarith

theorem next_tower {k h : ℕ} {ξ : ℝ} (hk : k ≤ tower h) (hb : bins ξ ≤ tower h)
    (hs : steps ξ ≤ tower h) (hh : 5 ≤ tower h) : nextBound ξ k ≤ tower (h+3) := by
  rw [show tower (h+3) = 2^(2^(2^tower h)) by rw [tower,tower,tower]]
  exact bound_algebra hk hb hs hh

theorem report_count {k L h : ℕ} (hk : k ≤ tower h) (hL : L ≤ tower h)
    (hh : 5 ≤ tower h) : L.factorial * k ≤ tower (h+3) := by
  have he : L^L ≤ (tower h)^(tower h) :=
    (Nat.pow_le_pow_left hL L).trans (Nat.pow_le_pow_right (by omega) hL)
  rw [mul_comm]
  refine (Nat.mul_le_mul hk (L.factorial_le_pow.trans he)).trans ?_
  have h₀ := bound_algebra (le_refl (tower h)) (le_refl _) (Nat.zero_le _) hh
  rw [pow_zero,mul_one] at h₀
  exact h₀

theorem chain_size {X : Type*} [Fintype X] [DecidableEq X] (C : ℕ → Cells X)
    {ξ : ℝ} (hc : (C 0).parts.card ≤ 1)
    (hg : ∀ i, (C (i+1)).parts.card ≤ nextBound ξ (C i).parts.card)
    {h : ℕ} (hb : bins ξ ≤ tower h) (hs : steps ξ ≤ tower h) (hh : 5 ≤ tower h) (i : ℕ) :
    (C i).parts.card ≤ tower (h + 3*i) := by
  induction i with
  | zero => simpa using hc.trans (show 1 ≤ tower h by omega)
  | succ i ih =>
    have hle := tower_mono (Nat.le_add_right h (3*i))
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (hg i).trans (next_tower ih (hb.trans hle) (hs.trans hle) (hh.trans hle))

#print axioms chain_size
#print axioms report_count
end
end RegularityTowerHeight
