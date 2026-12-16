import Papers.RegularityTowerHeight.StepBridge

/- v2 §§1.4, 5.1. Test against the actual mean of the parent pair. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y : Type*} [Fintype X] [Fintype Y] {W : X × Y → ℝ}
    {a : X → ℝ} {b : Y → ℝ} {u v ε : ℝ}

def regularPair (W : X × Y → ℝ) (u v ε : ℝ) (a : X → ℝ) (b : Y → ℝ) :=
  ∀ x y, Submass a u x → Submass b v y →
    |volume (tensor x y) W - volume (tensor a b) W * ((∑ i, x i)*(∑ j, y j))| ≤
      ε * ((∑ i, x i)*(∑ j, y j))

def irregular (W : X × Y → ℝ) (u v ε : ℝ) (a : X → ℝ) (b : Y → ℝ) : ℝ :=
  if regularPair W u v ε a b then 0 else 1

theorem centered_at (x : X → ℝ) (y : Y → ℝ) (c : ℝ) :
    volume (tensor x y) (fun z => W z - c) =
      volume (tensor x y) W - c * ((∑ i, x i) * ∑ j, y j) := by
  unfold volume
  have ht : ∑ i, tensor x y i = (∑ i, x i)*(∑ j, y j) := by
    simp only [tensor,Fintype.sum_prod_type,← mul_sum,← sum_mul]
  rw [mul_comm c,← ht, sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => mul_sub _ _ _

theorem room_regular (ha : Law a) (hb : Law b) (hu : u ≤ 1) (hv : v ≤ 1)
    (h : Room W u v (ε/2) a b) : regularPair W u v ε a b := by
  obtain ⟨c,_,hc⟩ := h
  have h0 := hc a b ⟨fun i => ⟨ha.pos i,le_rfl⟩,hu.trans_eq ha.total.symm⟩
    ⟨fun i => ⟨hb.pos i,le_rfl⟩,hv.trans_eq hb.total.symm⟩
  rw [centered_at,ha.total,hb.total,one_mul,mul_one,mul_one] at h0
  intro x y hx hy
  let T := (∑ i, x i)*(∑ j, y j)
  have ht : 0 ≤ T := mul_nonneg (sum_nonneg fun i _ => (hx.1 i).1)
    (sum_nonneg fun i _ => (hy.1 i).1)
  have h1 := hc x y hx hy
  rw [centered_at] at h1
  refine (abs_sub_le _ (c*T) _).trans ?_
  change |volume (tensor x y) W - c*T| + |c*T - volume (tensor a b) W*T| ≤ ε*T
  rw [← sub_mul,abs_mul,abs_of_nonneg ht,abs_sub_comm c]
  exact (add_le_add h1 (mul_le_mul_of_nonneg_right h0 ht)).trans_eq (by unfold T;ring)

theorem irregular_le_loss (ha : Law a) (hb : Law b) (hu : u ≤ 1) (hv : v ≤ 1) :
    irregular W u v ε a b ≤ loss W u v (ε/2) a b := by
  unfold irregular loss
  split_ifs with h k k
  · exact le_rfl
  · exact zero_le_one
  · exact (h (room_regular ha hb hu hv k)).elim
  · exact le_rfl
end V2

#print axioms V2.centered_at
#print axioms V2.room_regular
#print axioms V2.irregular_le_loss
end
end RegularityTowerHeight
