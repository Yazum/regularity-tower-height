import Papers.RegularityTowerHeight.Grid

/- v2 (2.3). Both indices range over all integers. Sum a separable majorant on an arbitrary finite set. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
def fade (i j : ℤ) := (7/8 : ℝ)^((i-j).natAbs)
def dyad (a : ℝ) (i : ℤ) := a*(2:ℝ)^i
abbrev Index := ℤ × ℤ

theorem fade_pos (i j : ℤ) : 0 < fade i j := by unfold fade;positivity

theorem dyad_pos {a : ℝ} (ha : 0 < a) (i : ℤ) : 0 < dyad a i := by
  exact mul_pos ha (zpow_pos (by norm_num) _)

theorem fade_sum (i : ℤ) (s : Finset ℤ) : (∑ j ∈ s, fade i j) ≤ 16 := by
  let d := fun j : ℤ => (i-j).natAbs
  have bound (t : Finset ℤ) (hi : Set.InjOn d ↑t) : ∑ j ∈ t, fade i j ≤ 8 := by
    have hs : t.image d ⊆ range (t.sup d+1) := by
      intro j hj
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.lt_succ_of_le (le_sup ha))
    calc
      _ = ∑ k ∈ t.image d, (7/8:ℝ)^k := (sum_image hi).symm
      _ ≤ ∑ k ∈ range (t.sup d+1), (7/8:ℝ)^k :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
      _ ≤ 8 := geom_bound _ (by norm_num) (by norm_num) (by norm_num) _
  rw [← sum_filter_add_sum_filter_not s (fun j => j ≤ i)]
  have h₁ := bound (s.filter fun j => j ≤ i) (by
    intro a ha b hb he
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    unfold d at he
    omega)
  have h₂ := bound (s.filter fun j => ¬j ≤ i) (by
    intro a ha b hb he
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    unfold d at he
    omega)
  linarith only [h₁,h₂]

theorem row_sum (p : Index) (s : Finset Index) :
    ∑ q ∈ s, fade p.1 q.1 * fade p.2 q.2 ≤ 256 := by
  let A := s.image Prod.fst
  let B := s.image Prod.snd
  have hs : s ⊆ A ×ˢ B := fun z h =>
    mem_product.mpr ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ =>
    mul_nonneg (fade_pos _ _).le (fade_pos _ _).le)).trans ?_
  rw [sum_product]
  simp_rw [← mul_sum,← sum_mul]
  exact (mul_le_mul (fade_sum _ _) (fade_sum _ _)
    (sum_nonneg fun _ _ => (fade_pos _ _).le) (by norm_num)).trans (by norm_num)
end V2

#print axioms V2.fade_sum
#print axioms V2.row_sum
end
end RegularityTowerHeight
