import Papers.RegularityTowerHeight.Draw

/- §3.2. Greedy exact-weight words by oversampling and trimming. The new word is chosen against all previous words at once. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open Real
open scoped Classical

variable {n : ℕ} {J : Type*}

def wordScore (q : ℝ) (T : J → Finset (Fin n)) (j : Option J) (i : Fin n) (b : Bool) :=
  match j with
  | none => q - bit b
  | some j => if i ∈ T j then bit b - q else 0

theorem word_centered (q : ℝ) (T : J → Finset (Fin n)) (j : Option J) (i : Fin n) :
    ∑ b, coin q b * wordScore q T j i b = 0 := by
  rw [Fintype.sum_bool]
  cases j <;> simp only [coin,wordScore,bit,if_true,Bool.false_eq_true,if_false]
  · ring
  split <;> ring

theorem word_bound {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (T : J → Finset (Fin n))
    (j : Option J) (i : Fin n) (b : Bool) : |wordScore q T j i b| ≤ 1 := by
  cases j <;> cases b <;> simp only [wordScore,bit,if_true,Bool.false_eq_true,if_false]
  all_goals try split_ifs
  all_goals (rw [abs_le];constructor <;> linarith)

def wordSet (a : Fin n → Bool) := univ.filter fun i => a i = true

theorem word_size (a : Fin n → Bool) (s : Finset (Fin n)) :
    ∑ i ∈ s, bit (a i) = ((s ∩ wordSet a).card : ℝ) := by
  simp only [bit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext i
  simp [wordSet]

theorem word_score (q : ℝ) (T : J → Finset (Fin n)) (a : Fin n → Bool) :
    (∑ i, wordScore q T none i (a i)) = n*q - (wordSet a).card ∧
    ∀ j, (∑ i, wordScore q T (some j) i (a i)) =
      ((T j ∩ wordSet a).card : ℝ) - (T j).card*q := by
  constructor
  · simp only [wordScore,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,word_size,univ_inter]
  intro j
  simp only [wordScore,← sum_filter]
  rw [show univ.filter (fun i => i ∈ T j) = T j by ext;simp,sum_sub_distrib,word_size,
    sum_const,nsmul_eq_mul]

theorem next_word [Fintype J] (T : J → Finset (Fin n)) {k : ℕ} {p ζ : ℝ}
    (ht : ∀ j, (T j).card ≤ k) (hk : (k:ℝ) = p*n)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hz : 0 < ζ) (hz' : ζ ≤ 1)
    (hcard : (Fintype.card J : ℝ) + 1 < exp (n*(ζ*p^2/8)^2)) :
    ∃ S : Finset (Fin n), S.card = k ∧ ∀ j, ((T j ∩ S).card : ℝ) ≤ (1+ζ)*p^2*n := by
  let t := ζ*p^2/8
  let q := p+2*t
  have ht0 : 0 < t := by unfold t;positivity
  have ht1 : t ≤ 1/8 := by
    have h := mul_le_of_le_one_left (sq_nonneg p) hz'
    unfold t
    nlinarith
  have hq : 0 ≤ q := by unfold q;positivity
  have hq' : q ≤ 1 := by unfold q;linarith
  have hc : (Fintype.card (Option J):ℝ)*exp (Fintype.card (Fin n)*t^2) <
      exp (t * (2*t*n)) := by
    rw [Fintype.card_option,Nat.cast_add,Nat.cast_one,Fintype.card_fin,
      show t * (2*t*n) = n*t^2 + n*t^2 by ring,exp_add]
    exact mul_lt_mul_of_pos_right hcard (exp_pos _)
  obtain ⟨a,ha⟩ := simultaneous_tests (fun _ : Fin n => coin q) (wordScore q T)
    (by intro _ b;cases b <;> simp [coin,hq,hq'])
    (by intro i;rw [Fintype.sum_bool];change q+(1-q)=1;ring)
    (word_centered q T) (word_bound hq hq' T) ht0.le (by linarith) hc
  have hm := ha none
  rw [(word_score q T a).1] at hm
  have hs : k ≤ (wordSet a).card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    unfold q at hm
    linarith
  obtain ⟨S,hS,hc'⟩ := exists_subset_card_eq hs
  refine ⟨S,hc',fun j => ?_⟩
  have hj := ha (some j)
  rw [(word_score q T a).2] at hj
  have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (ht j)) hq
  rw [hk] at h1
  have h2 := mul_le_mul_of_nonneg_right hp' (mul_nonneg ht0.le (Nat.cast_nonneg n))
  refine (Nat.cast_le.mpr (card_le_card (inter_subset_inter_left (s := T j) hS))).trans ?_
  unfold q at h1 hj
  unfold t at h1 hj h2
  linarith only [h1,hj,h2,mul_nonneg (show 0 ≤ ζ*p^2 by positivity) (Nat.cast_nonneg n)]

#print axioms word_centered
#print axioms word_score
#print axioms next_word
end
end RegularityTowerHeight
