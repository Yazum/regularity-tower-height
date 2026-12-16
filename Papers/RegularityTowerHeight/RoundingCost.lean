import Papers.RegularityTowerHeight.Weak
import Papers.RegularityTowerHeight.Actual

/- U5. Uniform rounding parameters. With K=tower h, use tower (h+2)
colours, inverse cut tolerance tower (h+4), and at most eleven extra levels. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {h : ℕ} {δ : ℝ}

theorem tower_cube (hh : 5 ≤ tower h) :
    (5:ℝ) * (tower h : ℝ)^3 ≤ tower (h+2) := by
  exact_mod_cast (show 5 * (tower h)^3 ≤ tower (h+2) from cubic_tower hh)

theorem tower_top (h : ℕ) : 0 < (tower h:ℝ) := by
  exact_mod_cast (Nat.zero_le h).trans_lt (tower_lower h)

theorem refinement_cap {ξ : ℝ} (hξ : 0 < ξ) (hh : 5 ≤ tower h)
    (hk : ξ⁻¹ ≤ (tower h:ℝ)) :
    bins ξ ≤ tower (h+2) ∧ steps ξ ≤ tower (h+2) := by
  have h5 : (5:ℝ) ≤ tower h := by exact_mod_cast hh
  have hlo : (tower h:ℝ) ≤ (tower h:ℝ)^2 := by nlinarith
  have hh' : (tower h:ℝ)^2 ≤ (tower h:ℝ)^3 := by
    rw [pow_succ];exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
  have hl := tower_cube hh
  have hsq := pow_le_pow_left₀ (by positivity) hk 2
  constructor
  · unfold bins
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add_one,one_div]
    linarith only [Nat.floor_le (inv_pos.mpr hξ).le,hk,hl,h5,hlo,hh']
  · unfold steps
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add_one,div_eq_mul_inv,← inv_pow]
    linarith only [Nat.floor_le (by positivity : 0 ≤ 2 * (ξ⁻¹)^2),hsq,hl,h5,hlo,hh']

theorem cube_budget (hδ : 0 < δ) (hh : 5 ≤ tower h)
    (ht : 1000 ≤ δ^3 * tower h) :
    2000 * (tower h : ℝ)^2 ≤ δ^3 * tower (h+2) := by
  have ha := mul_le_mul_of_nonneg_right ht (sq_nonneg (tower h:ℝ))
  have hb := mul_le_mul_of_nonneg_left (tower_cube hh) (pow_nonneg hδ.le 3)
  linarith only [ha,hb,sq_nonneg (tower h:ℝ)]

theorem colour_budget (hδ : 0 < δ) (h1 : δ ≤ 1) (hh : 5 ≤ tower h)
    (ht : 1000 ≤ δ^3 * tower h) : (tower h : ℝ) ≤ δ * tower (h+2) := by
  have hs := pow_le_pow_of_le_one hδ.le h1 (by decide : 1 ≤ 3)
  rw [pow_one] at hs
  have h5 : (5:ℝ) ≤ tower h := by exact_mod_cast hh
  have ha := mul_le_mul_of_nonneg_right hs (tower_top (h+2)).le
  have hl : (tower h:ℝ) ≤ (tower h:ℝ)^2 := by nlinarith
  linarith only [ha,h5,hl,cube_budget hδ hh ht]

theorem rounding_parameters {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {W : X × X → ℝ} (hw : Bounded W)
    (hδ : 0 < δ) (hh : 5 ≤ tower h) (ht : 1000 ≤ δ^3 * tower h)
    (hn : tower (h+11) ≤ Fintype.card X) :
    ∃ (H : Cells X) (ζ : ℝ), Weak W (step H H W) ζ ∧
      slippage H (tower (h+2)) ≤ (δ/2)^3/100 ∧
      (tower (h+2):ℝ)^2 * ζ ≤ (δ/2)^3/100 := by
  let ζ := (tower (h+4):ℝ)⁻¹
  have hζ : 0 < ζ := inv_pos.mpr (tower_top _)
  have hb (j : ℕ) : 5 ≤ tower (h+j) := hh.trans (tower_mono (Nat.le_add_right _ _))
  have ht' (j : ℕ) : 1000 ≤ δ^3 * tower (h+j) :=
    ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (tower_mono (Nat.le_add_right h j))) (pow_nonneg hδ.le 3))
  obtain ⟨hb',hs'⟩ := refinement_cap hζ (hb 4) (by unfold ζ;rw [inv_inv])
  obtain ⟨H,hH,_,hweak⟩ := weak_approx hw hζ (hb 6) hb' hs'
  refine ⟨H,ζ,hweak,?_,?_⟩
  · have hn' : 0 < (Fintype.card X:ℝ) := by positivity
    have hH' : (H.parts.card+1:ℝ) ≤ 2*(tower (h+9):ℝ) := by
      have ha : H.parts.card+1 ≤ 2*tower (h+9) := by change H.parts.card ≤ tower (h+9) at hH;have := hb 9;omega
      exact_mod_cast ha
    have hM : (tower (h+2):ℝ) ≤ tower (h+9) := Nat.cast_le.mpr (tower_mono (by omega))
    have ha := mul_le_mul hH' hM (tower_top _).le (mul_nonneg (by norm_num) (tower_top _).le)
    have hc := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hn) (pow_nonneg hδ.le 3)
    have he : 2000 * (tower (h+9):ℝ)^2 ≤ δ^3 * tower (h+11) := cube_budget hδ (hb 9) (ht' 9)
    unfold slippage unitMass
    rw [← mul_div_assoc,div_le_iff₀ hn']
    linarith only [ha,hc,he,sq_nonneg (tower (h+9):ℝ)]
  · unfold ζ
    rw [← div_eq_mul_inv,div_le_iff₀ (tower_top _)]
    have he : 2000 * (tower (h+2):ℝ)^2 ≤ δ^3 * tower (h+4) := cube_budget hδ (hb 2) (ht' 2)
    linarith only [he,sq_nonneg (tower (h+2):ℝ)]

#print axioms refinement_cap
#print axioms colour_budget
#print axioms rounding_parameters
end
end RegularityTowerHeight
