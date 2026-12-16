import Papers.RegularityTowerHeight.Colours
import Papers.RegularityTowerHeight.Quotas
import Mathlib.Algebra.Order.Floor.Semifield

/- U5. Turn the mixture into a true equipartition on the input set. The
spare colours impose no lower quotas. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] {m : ℕ}
    {p : J → ℝ} {K : J → X → ℝ}

def localMass (H : Cells X) (f : X → ℝ) (i : H.parts) := ∑ x ∈ i.val, f x

theorem sum_local (H : Cells X) (f : X → ℝ) : ∑ i, localMass H f i = ∑ x, f x := by
  rw [sum_cells H f]
  exact sum_attach H.parts (fun i => ∑ x ∈ i, f x)

theorem Mixture.local_marginal (hp : Mixture p K) (H : Cells X) (i : H.parts) :
    volume p (fun j => localMass H (K j) i) =
      i.val.card * (Fintype.card X : ℝ)⁻¹ := by
  unfold volume localMass
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ x ∈ i.val, uniform X x := sum_congr rfl fun x _ => hp.marginal x
    _ = _ := by rw [show uniform X = fun _ => (Fintype.card X : ℝ)⁻¹ from rfl,
      sum_const,nsmul_eq_mul]

omit [DecidableEq X] in
theorem Mixture.pure_bound (hp : Mixture p K) (s : Pure m p) (x : X) :
    K s.1 x ≤ m * uniform X x := by
  have h1 : (1:ℝ) ≤ m * p s.1 := by
    have hk : 1 ≤ ⌊(m:ℝ) * p s.1⌋₊ := Nat.lt_of_le_of_lt (Nat.zero_le _) s.2.isLt
    exact (Nat.one_le_floor_iff _).mp hk
  have hx := (hp.kernel s.1).pos x
  have h2 : p s.1 * K s.1 x ≤ uniform X x :=
    (single_le_sum (f := fun j => p j * K j x)
      (fun j _ => mul_nonneg (hp.law.pos j) ((hp.kernel j).pos x)) (mem_univ s.1)).trans_eq
        (hp.marginal x)
  calc
    _ ≤ m * p s.1 * K s.1 x := le_mul_of_one_le_left hx h1
    _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

def demand (H : Cells X) (m : ℕ) (p : J → ℝ) (K : J → X → ℝ) (i : H.parts)
    (s : Colour m p) : ℕ :=
  match s with
  | .inl a => ⌊((Fintype.card X : ℝ)/m) * localMass H (K a.1) i⌋₊
  | .inr _ => 0

theorem local_pos (hp : Mixture p K) (H : Cells X) (i : H.parts) (j : J) :
    0 ≤ localMass H (K j) i := sum_nonneg fun x _ => (hp.kernel j).pos x

theorem demand_rows [Nonempty X] (hp : Mixture p K) (H : Cells X) (hm : 0 < m)
    (i : H.parts) : ∑ s, demand H m p K i s ≤ i.val.card := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have hn : (Fintype.card X : ℝ) ≠ 0 := by positivity
  rw [Fintype.sum_sum_type]
  simp only [demand,sum_const_zero,add_zero]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_sum]
  refine (sum_le_sum fun s _ => Nat.floor_le (mul_nonneg (by positivity :
    0 ≤ (Fintype.card X:ℝ)/m) (local_pos hp H i s.1))).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (pure_sum hp.law m (fun j => localMass H (K j) i)
    (local_pos hp H i)) (by positivity : 0 ≤ (Fintype.card X:ℝ)/m)).trans_eq ?_
  rw [hp.local_marginal]
  field_simp

theorem demand_cols (hp : Mixture p K) (H : Cells X) (m : ℕ)
    (s : Colour m p) : ∑ i, demand H m p K i s ≤ Fintype.card X / m := by
  cases s with
  | inr a => simp [demand]
  | inl a =>
    rw [show Fintype.card X / m = ⌊(Fintype.card X:ℝ)/m⌋₊ by rw [Nat.floor_div_natCast,Nat.floor_natCast]]
    apply Nat.le_floor
    rw [Nat.cast_sum]
    refine (sum_le_sum fun i _ => Nat.floor_le (mul_nonneg (by positivity :
      0 ≤ (Fintype.card X:ℝ)/m) (local_pos hp H i a.1))).trans_eq ?_
    rw [← mul_sum,sum_local,(hp.kernel a.1).total,mul_one]

theorem allocate (hp : Mixture p K) (H : Cells X) (hm : 0 < m)
    (hn : m ≤ Fintype.card X) :
    ∃ P : Cells X, P.IsEquipartition ∧ P.parts.card = m ∧
      ∃ e : Colour m p ≃ P.parts, ∀ i (s : Pure m p),
        ⌊((Fintype.card X : ℝ)/m) * localMass H (K s.1) i⌋₊ ≤
          (i.val ∩ (e (.inl s)).val).card := by
  haveI : Nonempty X := Fintype.card_pos_iff.mp (hm.trans_le hn)
  have he := colour_count hp.law m
  obtain ⟨P,heq,e,ha⟩ := quotas H (demand H m p K)
    (by rw [he];exact hm) (by rw [he];exact hn) (demand_rows hp H hm)
    (by rw [he];exact demand_cols hp H m)
  have hcard := (Fintype.card_congr e.symm).trans he
  rw [Fintype.card_coe] at hcard
  exact ⟨P,heq,hcard,e,fun i s => ha i (.inl s)⟩

#print axioms Mixture.local_marginal
#print axioms Mixture.pure_bound
#print axioms allocate
end
end RegularityTowerHeight
