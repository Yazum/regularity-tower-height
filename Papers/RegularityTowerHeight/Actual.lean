import Papers.RegularityTowerHeight.Coupling

/- U5. Every pure colour of the integer partition can transfer all its
subsets to the old law at a loss at most (number of weak cells + 1)m/n. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] {m : ℕ}
  {p : J → ℝ} {K : J → X → ℝ}

def unitMass (X : Type*) [Fintype X] (m : ℕ) := (m:ℝ) / Fintype.card X
def actual (m : ℕ) (s : Finset X) (t : X) := if t ∈ s then unitMass X m else 0

theorem unitMass_nonneg (X : Type*) [Fintype X] (m : ℕ) : 0 ≤ unitMass X m := by
  unfold unitMass
  positivity

theorem actual_mass (m : ℕ) (s : Finset X) :
    ∑ t, actual m s t = (s.card:ℝ) * unitMass X m := by
  unfold actual
  rw [← sum_filter,show univ.filter (fun t => t ∈ s) = s by ext; simp,sum_const,nsmul_eq_mul]

theorem actual_sub (m : ℕ) (s : Finset X) :
    ∀ t, 0 ≤ actual m s t ∧ actual m s t ≤ m * uniform X t := by
  intro t
  simp only [actual,uniform,unitMass,div_eq_mul_inv]
  split <;> constructor <;> first | exact le_rfl | positivity

theorem actual_mono (m : ℕ) {s t : Finset X} (h : s ⊆ t) (x : X) :
    actual m s x ≤ actual m t x := by
  by_cases hx : x ∈ s
  · simp [actual,hx,h hx]
  · rw [actual,if_neg hx]
    exact (actual_sub m t x).1

theorem actual_cell (H : Cells X) (m : ℕ) (s : Finset X) (i : H.parts) :
    localMass H (actual m s) i = ((i.val ∩ s).card:ℝ) * unitMass X m := by
  unfold localMass actual
  rw [← sum_filter,show i.val.filter (fun t => t ∈ s) = i.val ∩ s by ext; simp,
    sum_const,nsmul_eq_mul]

theorem actual_near {P : Cells X} (hp : P.IsEquipartition) (he : P.parts.card = m)
    (hm : 0 < m) (s : P.parts) :
    1 - unitMass X m ≤ ∑ t, actual m s.val t ∧
    ∑ t, actual m s.val t ≤ 1 + unitMass X m := by
  have hn : m ≤ Fintype.card X := by simpa [he] using P.card_parts_le_card
  have hn' : 0 < (Fintype.card X:ℝ) := by exact_mod_cast hm.trans_le hn
  have hl : Fintype.card X / m ≤ s.val.card := by
    simpa [he] using hp.average_le_card_part s.property
  have hu : s.val.card ≤ Fintype.card X / m + 1 := by
    simpa [he] using hp.card_part_le_average_add_one s.property
  have hlo : (Fintype.card X:ℝ) ≤ (s.val.card + (1:ℝ)) * m := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_of_le hl)).le
  have hup : (s.val.card:ℝ) * m ≤ (Fintype.card X:ℝ) + m := by
    have h := Nat.mul_le_mul_right m hu
    rw [Nat.add_mul,Nat.one_mul] at h
    exact_mod_cast h.trans (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  rw [actual_mass,unitMass]
  constructor <;> field_simp <;> linarith

def slippage (H : Cells X) (m : ℕ) := (H.parts.card+1 : ℝ) * unitMass X m

theorem actual_matches (hp : Mixture p K) (H : Cells X) (hm : 0 < m)
    (hn : m ≤ Fintype.card X) :
    ∃ P : Cells X, P.IsEquipartition ∧ P.parts.card = m ∧
      ∃ e : Colour m p ≃ P.parts, ∀ s : Pure m p,
        Matches H (K s.1) (actual m (e (.inl s)).val) (slippage H m) := by
  obtain ⟨P,he,hsize,e,hq⟩ := allocate hp H hm hn
  refine ⟨P,he,hsize,e,fun s => match_quota H (hp.kernel s.1) (unitMass_nonneg X m)
    (actual_near he hsize hm _).2 ?_⟩
  intro i
  rw [actual_cell]
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (Fintype.card X : ℝ) := by exact_mod_cast hm.trans_le hn
  have hl := (Nat.lt_floor_add_one ((Fintype.card X:ℝ)/m * localMass H (K s.1) i)).le.trans
    (add_le_add (Nat.cast_le.mpr (hq i s)) (le_refl _))
  unfold unitMass
  field_simp at hl ⊢
  linarith only [hl]

#print axioms actual_near
#print axioms actual_matches
end
end RegularityTowerHeight
