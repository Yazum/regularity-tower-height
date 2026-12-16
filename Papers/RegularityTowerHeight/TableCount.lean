import Papers.RegularityTowerHeight.LabelGrowth

/- v2 Lemma 3.1. With the actual label sizes the concentration exponent beats all partial matching tests. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Real
variable {θ : ℝ} {n K : ℕ}

theorem size_exp (h : Small θ) (hn : 1 ≤ θ^1000*n) (hk : K ≤ n*nextSize θ n) :
    (K:ℝ)+1 ≤ exp (3*(θ^300*n)) := by
  let x := θ^300*n
  have hx : 8 ≤ x := (h.thick hn).1
  have hl : (nextSize θ n:ℝ) ≤ exp x := Nat.floor_le (exp_pos _).le
  have hu := (Nat.cast_le (α := ℝ)).mpr (h.increase hn)
  have hp : (2:ℝ) ≤ exp x := by linarith only [add_one_le_exp x,hx]
  have ha : (K:ℝ) ≤ (n:ℝ)*nextSize θ n := by exact_mod_cast hk
  have hb := ha.trans (mul_le_mul (hu.trans hl) hl (Nat.cast_nonneg _) (by positivity))
  change (K:ℝ)+1 ≤ exp (3*x)
  rw [show 3*x = x+x+x by ring,exp_add,exp_add]
  have hc : 1 ≤ exp x*exp x := by nlinarith only [hp]
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ exp x*exp x by positivity),hc,hb]

def accuracy (θ : ℝ) := θ^80/18
def costCount (K : ℕ) := (K+1)^K

theorem size_power (h : Small θ) (hn : 1 ≤ θ^1000*n) (hk : K ≤ n*nextSize θ n) :
    (costCount K:ℝ) ≤ exp (K*(3*(θ^300*n))) := by
  rw [costCount,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (size_exp h hn hk) _

theorem many_entries (h : Small θ) (hn : 1 ≤ θ^1000*n) (hk : K ≤ n*nextSize θ n)
    (hK : 1 ≤ K) {D : ℕ} (hD : n*K ≤ D) :
    128*(costCount K:ℝ)*costCount K < exp (D*(accuracy θ)^2/2) := by
  have ht := h.pos
  let x := θ^300*n
  have hx : 8 ≤ x := (h.thick hn).1
  have hu : 128 ≤ exp x := by
    have h2 : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
    calc
      (128:ℝ) = 2^7 := by norm_num
      _ ≤ (exp 1)^7 := pow_le_pow_left₀ (by norm_num) h2 _
      _ = exp ((7:ℕ)* (1:ℝ)) := (exp_nat_mul _ _).symm
      _ ≤ _ := exp_le_exp.mpr (by norm_num;linarith)
  have hb := size_power h hn hk
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul hu hb (Nat.cast_nonneg _)
    (exp_pos _).le) hb (Nat.cast_nonneg _) (by positivity)) ?_
  rw [← exp_add,← exp_add,exp_lt_exp]
  have hm : 10^6 * θ^140 ≤ (1:ℝ) := by
    have hz := pow_le_pow_of_le_one ht.le h.one (by decide : 8 ≤ 140)
    linarith only [hz,pow_le_pow_left₀ ht.le h.le 8]
  have h1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hd : (n:ℝ)*K ≤ D := by exact_mod_cast hD
  have h2 := mul_le_mul_of_nonneg_right hm (mul_nonneg
    (mul_nonneg (pow_nonneg ht.le 160) (Nat.cast_nonneg n)) (Nat.cast_nonneg K))
  have h3 := mul_le_mul_of_nonneg_left hd (pow_nonneg ht.le 160)
  have h4 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ x)
  unfold accuracy
  unfold x at *
  linarith only [h2,h3,h4,hx]
end V2

#print axioms V2.size_exp
#print axioms V2.size_power
#print axioms V2.many_entries
end
end RegularityTowerHeight
