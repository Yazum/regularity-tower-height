import Papers.RegularityTowerHeight.BlockLaw
import Papers.RegularityTowerHeight.Representative

/- v2 §5.1. The common block mass is the integer reservation divided by n/m+1. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {n m : ℕ} {H : Cells (Fin n)} {s : Finset (Fin n)} {μ : Fin n → ℝ} {τ : ℝ}

theorem block_mass (H : Cells (Fin n)) (s : Finset (Fin n)) (i : H.parts) :
    localMass H (blockLaw s) i = ((i.val ∩ s).card:ℝ) / s.card := by
  unfold localMass blockLaw
  rw [← sum_filter,show i.val.filter (fun t => t ∈ s) = i.val ∩ s by ext; simp,
    sum_const,nsmul_eq_mul,div_eq_mul_inv]

theorem quota_plan (hμ : Law μ) (hs : s.Nonempty)
    {t : ℝ} (ht : 0 < t) (hs' : (s.card : ℝ) ≤ t + 1)
    (hq : ∀ i : H.parts, ⌊t * localMass H μ i⌋₊ ≤ (i.val ∩ s).card)
    (hτ : 1 - (t - H.parts.card)/(t+1) ≤ τ) :
    Nonempty (BlockPlan (localMass H (blockLaw s)) (localMass H μ) τ) := by
  let a := localMass H μ
  let c := fun i => (⌊t * a i⌋₊:ℝ)/(t+1)
  have h := block_marginal_law H hμ
  have hc : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  refine plan_of_common (block_marginal_law H (block_law hs)) h (c := c) (fun i => by unfold c;positivity) ?_ ?_ ?_
  · intro i
    rw [block_mass]
    unfold c
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hq i)) (by positivity : 0 ≤ t+1)).trans
      (div_le_div_of_nonneg_left (by positivity) hc hs')
  · intro i
    unfold c
    rw [div_le_iff₀ (by positivity)]
    have ha : 0 ≤ a i := h.pos i
    exact (Nat.floor_le (mul_nonneg ht.le ha)).trans (by nlinarith)
  · have hh (i) : t * a i - 1 ≤ (⌊t * a i⌋₊:ℝ) := by
      linarith only [Nat.lt_floor_add_one (t * a i)]
    have he := sum_le_sum (s := univ) fun i _ => hh i
    have ha : ∑ i, a i = 1 := h.total
    rw [sum_sub_distrib,← mul_sum,ha,mul_one,sum_const,card_univ,Fintype.card_coe,
      nsmul_eq_mul,mul_one] at he
    unfold c
    rw [← sum_div]
    exact (by linarith only [hτ] : 1-τ ≤ (t-H.parts.card)/(t+1)).trans
      (div_le_div_of_nonneg_right he (by positivity))

theorem quota_error (hm : 0 < m) (hn : 0 < n) (hτ : 0 ≤ τ)
    (h : ((H.parts.card:ℝ)+1)*m ≤ τ*n) :
    1 - ((n:ℝ)/m - H.parts.card)/((n:ℝ)/m+1) ≤ τ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  field_simp
  nlinarith only [h,mul_nonneg hτ hm'.le]
end V2

#print axioms V2.block_mass
#print axioms V2.quota_plan
#print axioms V2.quota_error
end
end RegularityTowerHeight
