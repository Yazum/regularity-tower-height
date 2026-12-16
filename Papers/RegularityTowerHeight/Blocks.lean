import Papers.RegularityTowerHeight.Specification
import Mathlib.Tactic.FieldSimp

/- L6, line 166. Counting ordered pairs is distinct from charging their mass. -/
namespace RegularityTowerHeight
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

def mass (s : Finset (Fin n)) : ℝ := (s.card : ℝ) / n

theorem mass_nonneg (s : Finset (Fin n)) : 0 ≤ mass s :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

variable (P : Finpartition (univ : Finset (Fin n)))

theorem card_bound : P.parts.card ≤ n := by simpa using P.card_parts_le_card

theorem sum_mass (hn : 0 < n) : ∑ s ∈ P.parts, mass s = 1 := by
  unfold mass
  rw [← sum_div, ← Nat.cast_sum, P.sum_card_parts, card_univ, Fintype.card_fin,
    div_self (by exact_mod_cast hn.ne')]

theorem size_bounds (hp : P.IsEquipartition) (hm : 0 < P.parts.card)
    {s : Finset (Fin n)} (hs : s ∈ P.parts) :
    (n : ℝ) ≤ (s.card + (1:ℝ)) * P.parts.card ∧
    (s.card : ℝ) * P.parts.card ≤ (n : ℝ) + P.parts.card := by
  have hl : n / P.parts.card ≤ s.card := by simpa using hp.average_le_card_part hs
  have hu : s.card ≤ n / P.parts.card + 1 := by simpa using hp.card_part_le_average_add_one hs
  constructor
  · have := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_of_le hl)
    exact_mod_cast this.le
  · have h := Nat.mul_le_mul_right P.parts.card hu
    rw [Nat.add_mul, Nat.one_mul] at h
    exact_mod_cast h.trans (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

theorem mass_bounds (hp : P.IsEquipartition) (hm : 0 < P.parts.card)
    {s : Finset (Fin n)} (hs : s ∈ P.parts) :
    1 / (2 * (P.parts.card : ℝ)) ≤ mass s ∧ mass s ≤ 2 / (P.parts.card : ℝ) := by
  have hm' : 0 < (P.parts.card : ℝ) := by exact_mod_cast hm
  have hn : 0 < (n : ℝ) := by exact_mod_cast hm.trans_le (card_bound P)
  have hmn : (P.parts.card : ℝ) ≤ n := by exact_mod_cast card_bound P
  have hs' : 1 ≤ (s.card : ℝ) := by
    exact_mod_cast (show 1 ≤ s.card from card_pos.mpr (P.nonempty_of_mem_parts hs))
  obtain ⟨hl,hu⟩ := size_bounds P hp hm hs
  unfold mass
  rw [div_le_div_iff₀ (by positivity) hn, div_le_div_iff₀ hn hm']
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_right hs' hm'.le]
  · linarith only [hu,hmn]

theorem size_margin {ε : ℝ} {M : ℕ} (he : 0 < ε)
    (hp : P.IsEquipartition) (hm : 0 < P.parts.card) (hM : P.parts.card ≤ M)
    (hn : (M : ℝ) * (2 / ε + 1) ≤ n) {s : Finset (Fin n)} (hs : s ∈ P.parts) :
    2 ≤ (s.card : ℝ)*ε := by
  have hm' : 0 < (P.parts.card : ℝ) := by exact_mod_cast hm
  have h := (mul_le_mul_of_nonneg_right (show (P.parts.card : ℝ) ≤ M by exact_mod_cast hM)
    (show (0:ℝ) ≤ 2 / ε + 1 by positivity)).trans (hn.trans (size_bounds P hp hm hs).1)
  rw [mul_comm] at h
  exact (div_le_iff₀ he).mp (le_of_add_le_add_right (le_of_mul_le_mul_right h hm'))

theorem diag_budget (hp : P.IsEquipartition) (hm : 0 < P.parts.card) :
    ∑ p ∈ P.parts.diag, mass p.1 * mass p.2 ≤ 2 / (P.parts.card : ℝ) := by
  rw [sum_diag]
  calc
    _ ≤ ∑ s ∈ P.parts, mass s * (2 / (P.parts.card : ℝ)) :=
      sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (mass_bounds P hp hm hs).2 (mass_nonneg s)
    _ = _ := by rw [← sum_mul, sum_mass P (hm.trans_le (card_bound P)), one_mul]

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def exceptions (ε : ℝ) := P.parts.diag ∪ Bad G ε P

theorem exceptions_budget {ε : ℝ} (he : 0 < ε) (hp : P.IsEquipartition)
    (hmin : ⌈ε⁻¹⌉₊ ≤ P.parts.card) (hbad : ((Bad G ε P).card : ℝ) ≤ (P.parts.card : ℝ)^2 * ε) :
    ∑ p ∈ exceptions P G ε, mass p.1 * mass p.2 ≤ 6 * ε := by
  have hm : 0 < P.parts.card := (Nat.ceil_pos.mpr (inv_pos.mpr he)).trans_le hmin
  have hm' : 0 < (P.parts.card : ℝ) := by exact_mod_cast hm
  have hdi : Disjoint P.parts.diag (Bad G ε P) :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      (mem_offDiag.mp (mem_filter.mp hy).1).2.2 (mem_diag.mp hx).2
  rw [exceptions, sum_union hdi]
  have hrec : 1 / (P.parts.card : ℝ) ≤ ε := by
    rw [one_div, inv_le_comm₀ hm' he]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hmin)
  have hb : ∑ p ∈ Bad G ε P, mass p.1 * mass p.2 ≤ 4 * ε := by
    calc
      _ ≤ ∑ _p ∈ Bad G ε P, (2 / (P.parts.card : ℝ))^2 := by
        refine sum_le_sum fun p h => ?_
        obtain ⟨ha,hb',_⟩ := mem_offDiag.mp (mem_filter.mp h).1
        rw [sq]
        exact mul_le_mul (mass_bounds P hp hm ha).2 (mass_bounds P hp hm hb').2
          (mass_nonneg _) (by positivity)
      _ = ((Bad G ε P).card : ℝ) * (2 / (P.parts.card : ℝ))^2 := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ (P.parts.card : ℝ)^2 * ε * (2 / (P.parts.card : ℝ))^2 :=
        mul_le_mul_of_nonneg_right hbad (sq_nonneg _)
      _ = 4 * ε := by field_simp; ring
  have hd := diag_budget P hp hm
  rw [show 2 / (P.parts.card : ℝ) = 2 * (1 / (P.parts.card : ℝ)) by ring] at hd
  linarith only [hb,hd,hrec]

theorem good_outside {ε : ℝ} {s t : Finset (Fin n)} (hs : s ∈ P.parts) (ht : t ∈ P.parts)
    (hex : (s,t) ∉ exceptions P G ε) : Good G ε s t := by
  by_contra hbad
  apply hex
  rcases eq_or_ne s t with h | h
  · exact mem_union_left _ (mem_diag.mpr ⟨hs,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨hs,ht,h⟩,hbad⟩)

#print axioms size_margin
#print axioms mass_bounds
#print axioms exceptions_budget
end
end RegularityTowerHeight
