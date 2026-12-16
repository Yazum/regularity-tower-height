import Papers.RegularityTowerHeight.Specification
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp

/- The least universal bound and the literal binary iterated logarithm. -/
namespace RegularityTowerHeight
open Finset
open scoped Classical
noncomputable section

theorem Valid.mono {ε : ℝ} {M N : ℕ} (hM : Valid ε M) (h : M ≤ N) :
    Valid ε N := by
  intro n hn G inst
  obtain ⟨P, hp, hl, hu, hc, hb⟩ := hM n hn G
  exact ⟨P, hp, hl, hu.trans h, hc, hb⟩

def R (ε : ℝ) (he : 0 < ε) : ℕ := Nat.find (valid_exists he)

theorem R_valid {ε : ℝ} (he : 0 < ε) : Valid ε (R ε he) :=
  Nat.find_spec (valid_exists he)

theorem valid_iff {ε : ℝ} (he : 0 < ε) (M : ℕ) :
    Valid ε M ↔ R ε he ≤ M :=
  ⟨fun h => Nat.find_min' (valid_exists he) h, fun h => (R_valid he).mono h⟩

theorem R_lower {ε : ℝ} (he : 0 < ε) : ⌈ε⁻¹⌉₊ ≤ R ε he := by
  obtain ⟨_, _, hl, hu, _⟩ := R_valid he ⌈ε⁻¹⌉₊ le_rfl ⊥
  exact hl.trans hu

theorem R_pos {ε : ℝ} (he : 0 < ε) : 0 < R ε he :=
  (Nat.ceil_pos.mpr (inv_pos.mpr he)).trans_le (R_lower he)

/-- Binary logarithms are taken only until the value reaches 1. -/
def reached : ℕ → ℝ → Prop
  | 0, x => x ≤ 1
  | h + 1, x => x ≤ 1 ∨ (1 < x ∧ reached h (Real.logb 2 x))

theorem tower_lower (h : ℕ) : h < tower h := by
  induction h with
  | zero => simp [tower]
  | succ h ih =>
    rw [tower]
    exact lt_of_le_of_lt ih (Nat.lt_two_pow_self)

theorem reached_iff (h : ℕ) (x : ℝ) : reached h x ↔ x ≤ (tower h : ℝ) := by
  induction h generalizing x with
  | zero => simp [reached, tower]
  | succ h ih =>
    rw [reached]
    rcases le_or_gt x 1 with hx | hx
    · have hone : 1 ≤ (tower (h+1) : ℝ) := by
        exact_mod_cast (show 1 ≤ tower (h+1) by have := tower_lower (h+1); omega)
      exact iff_of_true (Or.inl hx) (hx.trans hone)
    · rw [or_iff_right (not_le.mpr hx), and_iff_right hx, ih,
        Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < x),
        Real.rpow_natCast, tower, Nat.cast_pow, Nat.cast_ofNat]

theorem reaches (N : ℕ) : ∃ h, reached h N :=
  ⟨N, (reached_iff N N).mpr (Nat.cast_le.mpr (tower_lower N).le)⟩

def lgStar (N : ℕ) : ℕ := Nat.find (reaches N)

theorem lgStar_le_iff (N h : ℕ) : lgStar N ≤ h ↔ N ≤ tower h := by
  have hmono : Monotone tower := monotone_nat_of_le_succ fun i => by
    rw [tower]
    exact Nat.lt_two_pow_self.le
  constructor
  · intro hle
    have h' : reached (lgStar N) N := Nat.find_spec (reaches N)
    exact (Nat.cast_le.mp ((reached_iff _ _).mp h')).trans (hmono hle)
  · exact fun hn => Nat.find_min' (reaches N) ((reached_iff _ _).mpr (Nat.cast_le.mpr hn))

theorem height_iff {ε : ℝ} (he : 0 < ε) (h : ℕ) :
    Height ε h ↔ lgStar (R ε he) = h := by
  have hv (j : ℕ) : Valid ε (tower j) ↔ lgStar (R ε he) ≤ j :=
    (valid_iff he _).trans (lgStar_le_iff _ _).symm
  constructor
  · rintro ⟨hh, hmin⟩
    exact le_antisymm ((hv _).mp hh)
      (le_of_not_gt fun hlt => hmin _ hlt ((hv _).mpr le_rfl))
  · rintro rfl
    exact ⟨(hv _).mpr le_rfl, fun _ hj hv' => hj.not_ge ((hv _).mp hv')⟩

/-- The scale in THEOREM.md. Only the exponent uses real powers. -/
def scale (ε : ℝ) := ε ^ (-(9/2 : ℝ)) / Real.log (1 / ε)

theorem scale_identity {ε : ℝ} (he : 0 < ε) :
    scale ε = 1 / (ε^4 * Real.sqrt ε * Real.log (1 / ε)) := by
  unfold scale
  rw [Real.rpow_neg he.le, show (9/2 : ℝ) = (4 : ℕ) + 1/2 by norm_num,
    Real.rpow_add he, Real.rpow_natCast, ← Real.sqrt_eq_rpow, ← one_div, div_div]

def ExactStatement : Prop :=
  ∃ c C e : ℝ, 0 < c ∧ 0 < C ∧ 0 < e ∧ e < 1/2 ∧
    ∀ ε : ℝ, ∀ he : 0 < ε, ε ≤ e →
      c * scale ε ≤ (lgStar (R ε he) : ℝ) ∧ (lgStar (R ε he) : ℝ) ≤ C * scale ε

theorem candidate_iff_exact : Candidate ↔ ExactStatement := by
  have equiv (c C ε : ℝ) (he : 0 < ε) (hsmall : ε < 1) (x : ℝ) :
      (c ≤ x * ε^4 * Real.sqrt ε * Real.log (1 / ε) ∧
        x * ε^4 * Real.sqrt ε * Real.log (1 / ε) ≤ C) ↔
      (c * scale ε ≤ x ∧ x ≤ C * scale ε) := by
    have hlog := Real.log_pos (show 1 < 1 / ε from (one_lt_div he).mpr hsmall)
    have hd : 0 < ε^4 * Real.sqrt ε * Real.log (1 / ε) := by positivity
    rw [scale_identity he, ← mul_div_assoc, ← mul_div_assoc, mul_one, mul_one,
      div_le_iff₀ hd, le_div_iff₀ hd]
    simp only [mul_assoc]
  constructor
  · rintro ⟨c,C,e,hc,hC,he,he',h⟩
    refine ⟨c,C,e,hc,hC,he,he',fun ε hε hle => ?_⟩
    obtain ⟨j,hj,hs⟩ := h ε hε hle
    rw [(height_iff hε j).mp hj]
    exact (equiv c C ε hε (by linarith) _).mp hs
  · rintro ⟨c,C,e,hc,hC,he,he',h⟩
    exact ⟨c,C,e,hc,hC,he,he',fun ε hε hle =>
      ⟨_, (height_iff hε _).mpr rfl, (equiv c C ε hε (by linarith) _).mpr (h ε hε hle)⟩⟩

#print axioms R_valid
#print axioms height_iff
#print axioms candidate_iff_exact
end
end RegularityTowerHeight
