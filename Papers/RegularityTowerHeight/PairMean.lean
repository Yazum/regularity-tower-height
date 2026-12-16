import Papers.RegularityTowerHeight.CoordinateExposure
import Papers.RegularityTowerHeight.Draw

/- v2 Lemma 3.1. Repeated Bernoulli entries count once for any subset of the two copies. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Function
abbrev Choices := Bool × Bool
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℝ}

def sampled (b : Choices) (i j : I) (z : I → Bool) :=
  (if b.1 then bit (z i) else 1) * (if b.2 then bit (z j) else 1)

def pairMean (p : ℝ) (b : Choices) (same : Prop) :=
  if b.1 then (if b.2 then (if same then p else p*p) else p)
  else (if b.2 then p else 1)

theorem coin_law (hp : 0 ≤ p) (hq : p ≤ 1) : Law (coin p) := by
  constructor
  · intro b;cases b <;> simp [coin,hp,hq]
  rw [Fintype.sum_bool]
  simp [coin]

def trials (I : Type*) [Fintype I] [DecidableEq I] (p : ℝ) :=
  productLaw (fun _ : I => coin p)

theorem coin_one (hp : 0 ≤ p) (hq : p ≤ 1) (i : I) :
    volume (trials I p) (fun z => bit (z i)) = p := by
  have h := coin_law hp hq
  unfold trials
  rw [← average_total (fun _ => h) i]
  have he (z : I → Bool) : averageAt (fun _ => coin p) i (fun y => bit (y i)) z = p := by
    simp [averageAt,volume,coin,bit]
  rw [funext he,(prod_law (fun _ : I => h)).const]

theorem coin_two (hp : 0 ≤ p) (hq : p ≤ 1) (i j : I) :
    volume (trials I p) (fun z => bit (z i)*bit (z j)) = if i = j then p else p*p := by
  by_cases hij : i = j
  · subst j
    have he (b : Bool) : bit b * bit b = bit b := by cases b <;> simp [bit]
    simp only [he,coin_one hp hq,if_true]
  rw [if_neg hij]
  have h := coin_law hp hq
  have he (z : I → Bool) :
      averageAt (fun _ => coin p) i (fun y => bit (y i)*bit (y j)) z = p*bit (z j) := by
    simp [averageAt,volume,coin,bit,update_of_ne (Ne.symm hij)]
  unfold trials
  rw [← average_total (fun _ => h) i]
  rw [funext he,vol_smul]
  exact congrArg (p * ·) (coin_one hp hq j)

theorem sampled_mean (hp : 0 ≤ p) (hq : p ≤ 1) (b : Choices) (i j : I) :
    volume (trials I p) (sampled b i j) = pairMean p b (i = j) := by
  have h : Law (trials I p) := prod_law fun _ => coin_law hp hq
  rcases b with ⟨u,v⟩
  unfold sampled pairMean
  cases u <;> cases v <;> simp only [Bool.false_eq_true,if_false,if_true,one_mul,mul_one]
  · exact h.const _
  · exact coin_one hp hq j
  · exact coin_one hp hq i
  · rw [coin_two hp hq i j]
    split <;> simp_all only

omit [Fintype I] [DecidableEq I] in
theorem sampled_range (b : Choices) (i j : I) : Bounded (sampled b i j) := by
  intro z
  unfold sampled bit
  split_ifs <;> norm_num

theorem pairMean_range (hp : 0 ≤ p) (hq : p ≤ 1) (b : Choices) (same : Prop) :
    0 ≤ pairMean p b same ∧ pairMean p b same ≤ 1 := by
  unfold pairMean
  split_ifs <;> first | exact ⟨hp,hq⟩ | exact ⟨zero_le_one,le_rfl⟩ |
    exact ⟨mul_nonneg hp hp,(mul_le_of_le_one_left hp hq).trans hq⟩
end V2

#print axioms V2.coin_two
#print axioms V2.sampled_mean
#print axioms V2.sampled_range
#print axioms V2.pairMean_range
end
end RegularityTowerHeight
