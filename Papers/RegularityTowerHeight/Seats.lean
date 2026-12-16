import Papers.RegularityTowerHeight.QuotaPlan

/- v2 §5.1. Apply the integer quotas once and attach a block coupling to every representative. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {n m : ℕ} {J : Type*} [Fintype J] {p : J → ℝ} {K : J → Fin n → ℝ}
    {H P : Cells (Fin n)} {τ : ℝ}

theorem new_cap (hp : P.IsEquipartition) (hP : P.parts.card = m)
    (hm : 0 < m) (hn : m ≤ n) (s : P.parts) (i : Fin n) :
    blockLaw s.val i ≤ 2*m * uniform (Fin n) i := by
  have h₀ : 0 < s.val.card := card_pos.mpr (P.nonempty_of_mem_parts s.property)
  have h₁ : 0 < (s.val.card:ℝ) := by exact_mod_cast h₀
  have h₂ : 0 < (n:ℝ) := by exact_mod_cast hm.trans_le hn
  have hl : n / m ≤ s.val.card := by
    simpa [hP] using hp.average_le_card_part s.property
  have h := ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_of_le hl)).le
  have hh : (n:ℝ) ≤ 2*m*s.val.card := by
    exact_mod_cast h.trans (by nlinarith : (s.val.card+1)*m ≤ 2*m*s.val.card)
  simp only [blockLaw,uniform,Fintype.card_fin]
  split
  · field_simp;linarith
  · positivity

structure Seats (H : Cells (Fin n)) (m : ℕ) (p : J → ℝ) (K : J → Fin n → ℝ) (τ : ℝ) where
  cells : Cells (Fin n)
  equi : cells.IsEquipartition
  count : cells.parts.card = m
  name : Colour m p ≃ cells.parts
  good : ∀ s : Pure m p, Replacement H m τ (blockLaw (name (.inl s)).val) (K s.1)

theorem seats (hp : Mixture p K) (hm : 0 < m) (hn : m ≤ n) (hτ : 0 ≤ τ)
    (hb : ((H.parts.card:ℝ)+1)*m ≤ τ*n) : Nonempty (Seats H m p K τ) := by
  obtain ⟨P,he,hP,e,hq⟩ := allocate hp H hm (by simpa using hn)
  have h₀ := hm.trans_le hn
  refine ⟨⟨P,he,hP,e,?_⟩⟩
  intro s
  let S := e (.inl s)
  have hs := P.nonempty_of_mem_parts S.property
  refine ⟨block_law hs,hp.kernel _,new_cap he hP hm hn S,hp.pure_bound s,?_⟩
  have ht : (S.val.card:ℝ) ≤ (n:ℝ)/m + 1 := by
    have hu : S.val.card ≤ n / m + 1 := by simpa [hP] using he.card_part_le_average_add_one S.property
    refine (Nat.cast_le (α := ℝ) |>.mpr hu).trans ?_
    rw [Nat.cast_add_one]
    exact add_le_add (by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < m)]
      exact_mod_cast Nat.div_mul_le_self n m) le_rfl
  exact quota_plan (hp.kernel _) hs (by positivity) ht
    (fun i => by simpa only [Fintype.card_fin] using hq i s) (quota_error hm h₀ hτ hb)
end V2

#print axioms V2.new_cap
#print axioms V2.seats
end
end RegularityTowerHeight
