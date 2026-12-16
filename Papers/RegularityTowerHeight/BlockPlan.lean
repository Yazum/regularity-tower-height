import Papers.RegularityTowerHeight.Rooms

/- v2 §5.1. Match reserved mass on the diagonal and couple the remainders independently. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {I : Type*} [Fintype I] {a b : I → ℝ} {τ : ℝ}

structure BlockPlan (a b : I → ℝ) (τ : ℝ) where
  joint : I → I → ℝ
  pos : ∀ i j, 0 ≤ joint i j
  first : ∀ i, ∑ j, joint i j = a i
  second : ∀ j, ∑ i, joint i j = b j
  agreement : 1 - τ ≤ ∑ i, joint i i

theorem remainder_ratio (h : Law a) {c : I → ℝ} (ha : ∀ i, c i ≤ a i) (i : I) :
    (a i - c i) * (1 - ∑ j, c j) / (1 - ∑ j, c j) = a i - c i := by
  by_cases hz : 1 - ∑ j, c j = 0
  · have hh := single_le_sum (s := univ) (f := fun k => a k - c k)
      (fun k _ => sub_nonneg.mpr (ha k)) (mem_univ i)
    rw [sum_sub_distrib,h.total,hz] at hh
    change a i - c i ≤ 0 at hh
    rw [le_antisymm hh (sub_nonneg.mpr (ha i)),zero_mul,zero_div]
  exact mul_div_cancel_right₀ _ hz

theorem plan_of_common (h : Law a) (k : Law b) {c : I → ℝ}
    (hc : ∀ i, 0 ≤ c i) (ha : ∀ i, c i ≤ a i) (hb : ∀ i, c i ≤ b i)
    (he : 1 - τ ≤ ∑ i, c i) : Nonempty (BlockPlan a b τ) := by
  let D := 1 - ∑ i, c i
  have hd : 0 ≤ D := sub_nonneg.mpr ((sum_le_sum fun i _ => ha i).trans_eq h.total)
  let R := fun i j => (a i - c i) * (b j - c j) / D
  have hr (i j) : 0 ≤ R i j := div_nonneg
    (mul_nonneg (sub_nonneg.mpr (ha i)) (sub_nonneg.mpr (hb j))) hd
  refine ⟨⟨fun i j => (if i = j then c i else 0) + R i j,?_,?_,?_,?_⟩⟩
  · intro i j
    exact add_nonneg (by split; exact hc i; exact le_rfl) (hr i j)
  · intro i
    simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,R,← sum_div,← mul_sum,
      sum_sub_distrib,k.total,D,remainder_ratio h ha,add_sub_cancel]
  · intro j
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,R,← sum_div,← sum_mul,
      sum_sub_distrib,h.total,D]
    rw [mul_comm,remainder_ratio k hb,add_sub_cancel]
  · exact he.trans (sum_le_sum fun i _ => by simp only [ite_true]; exact le_add_of_nonneg_right (hr i i))

theorem BlockPlan.test (P : BlockPlan a b τ) (ha : Law a) {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ a i) :
    ∃ y z : I → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ b i) ∧ (∑ i, y i) = ∑ i, x i ∧
      (∀ i, 0 ≤ z i ∧ z i ≤ x i ∧ z i ≤ y i) ∧ (∑ i, x i) - ∑ i, z i ≤ τ := by
  obtain ⟨f,hf,he⟩ := sub_test hx
  let F := fun i j => P.joint i j * f i
  have hp (i j) : 0 ≤ F i j := mul_nonneg (P.pos _ _) (hf i).1
  have hrow (i) : ∑ j, F i j = x i := by rw [← he]; simp only [F,← sum_mul,P.first]
  refine ⟨fun j => ∑ i, F i j,fun i => F i i,?_,?_,?_,?_⟩
  · intro j
    exact ⟨sum_nonneg fun i _ => hp i j,(sum_le_sum fun i _ =>
      mul_le_of_le_one_right (P.pos i j) (hf i).2).trans_eq (P.second j)⟩
  · rw [sum_comm];exact sum_congr rfl fun i _ => hrow i
  · intro i
    exact ⟨hp _ _ ,(single_le_sum (fun j _ => hp i j) (mem_univ i)).trans_eq
      (hrow i),single_le_sum (fun j _ => hp j i) (mem_univ i)⟩
  · have hh (i : I) : x i - F i i ≤ a i - P.joint i i := by
      rw [← he i,show F i i = P.joint i i * f i from rfl,← sub_mul]
      exact mul_le_of_le_one_right (sub_nonneg.mpr ((single_le_sum (fun j _ => P.pos i j) (mem_univ i)).trans_eq (P.first i))) (hf i).2
    have hs := sum_le_sum (s := univ) fun i _ => hh i
    rw [sum_sub_distrib,sum_sub_distrib,ha.total] at hs
    linarith only [hs,P.agreement]
end V2

#print axioms V2.plan_of_common
#print axioms V2.BlockPlan.test
end
end RegularityTowerHeight
