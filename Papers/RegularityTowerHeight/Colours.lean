import Papers.RegularityTowerHeight.Reports

/- U5. Replicate each old colour by the floor of its ideal multiplicity.
Charge every ordered pair involving a spare colour. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {J I : Type*} [Fintype J] [Fintype I] {p : J → ℝ} {q : I → ℝ} {m n : ℕ}

def multiplicity (m : ℕ) (p : J → ℝ) (j : J) := ⌊m * p j⌋₊
abbrev Pure (m : ℕ) (p : J → ℝ) := (j : J) × Fin (multiplicity m p j)
def spare (m : ℕ) (p : J → ℝ) := m - Fintype.card (Pure m p)
abbrev Colour (m : ℕ) (p : J → ℝ) := Pure m p ⊕ Fin (spare m p)

theorem pure_sum (hp : Law p) (m : ℕ) (F : J → ℝ) (hf : ∀ j, 0 ≤ F j) :
    (∑ j : Pure m p, F j.1) ≤ m * volume p F := by
  rw [Fintype.sum_sigma,volume,mul_sum]
  refine sum_le_sum fun j _ => ?_
  change (∑ _ : Fin (multiplicity m p j), F j) ≤ _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (Nat.cast_nonneg m)
    (hp.pos j))) (hf j)

theorem pure_count (hp : Law p) (m : ℕ) : Fintype.card (Pure m p) ≤ m := by
  have h := pure_sum hp m (fun _ => 1) (fun _ => zero_le_one)
  rw [hp.const,sum_const,card_univ,nsmul_eq_mul,mul_one,mul_one] at h
  exact_mod_cast h

theorem colour_count (hp : Law p) (m : ℕ) : Fintype.card (Colour m p) = m := by
  rw [Fintype.card_sum,Fintype.card_fin,spare,Nat.add_sub_of_le (pure_count hp m)]

theorem spare_le (hp : Law p) (m : ℕ) : spare m p ≤ Fintype.card J := by
  have h := sum_le_sum (s := (univ : Finset J)) fun j _ => (Nat.lt_floor_add_one
    ((m:ℝ) * p j)).le
  rw [← mul_sum,hp.total,mul_one,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,mul_one,← Nat.cast_sum] at h
  unfold spare
  have hc : Fintype.card (Pure m p) = ∑ j, ⌊(m:ℝ) * p j⌋₊ := by
    rw [Fintype.card_sigma]
    exact sum_congr rfl fun j _ => Fintype.card_fin (multiplicity m p j)
  rw [hc]
  have hk : m ≤ (∑ j, ⌊(m:ℝ) * p j⌋₊) + Fintype.card J := by exact_mod_cast h
  omega

def marked (L : J → I → ℝ) (s : Colour m p) (t : Colour n q) : ℝ :=
  match s,t with
  | .inl a,.inl b => L a.1 b.1
  | _,_ => 1

theorem total_marked (hp : Law p) (hq : Law q) (m n : ℕ)
    (L : J → I → ℝ) (hl : ∀ i j, 0 ≤ L i j) :
    (∑ s : Colour m p, ∑ t : Colour n q, marked L s t) ≤
      (m:ℝ) * n * volume p (fun i => volume q (L i)) +
      (m:ℝ) * Fintype.card I + Fintype.card J * (n:ℝ) := by
  have hs := pure_sum hp m (fun i => volume q (L i))
    (fun i => sum_nonneg fun j _ => mul_nonneg (hq.pos j) (hl i j))
  rw [Fintype.sum_sum_type]
  apply add_le_add
  · simp_rw [Fintype.sum_sum_type]
    change (∑ s : Pure m p, ((∑ t : Pure n q, L s.1 t.1) +
      ∑ _t : Fin (spare n q), (1:ℝ))) ≤ _
    rw [sum_add_distrib]
    apply add_le_add
    · refine (sum_le_sum fun s _ => pure_sum hq n (L s.1) (hl s.1)).trans ?_
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)).trans_eq (by ring)
    · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      exact mul_le_mul (Nat.cast_le.mpr (pure_count hp m)) (Nat.cast_le.mpr (spare_le hq n))
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · have he (s : Fin (spare m p)) (t : Colour n q) :
        marked (m := m) (p := p) L (.inr s) t = 1 := by cases t <;> rfl
    simp only [he,sum_const,card_univ,colour_count hq,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (spare_le hp m)) (Nat.cast_nonneg _)

#print axioms colour_count
#print axioms spare_le
#print axioms total_marked
end
end RegularityTowerHeight
