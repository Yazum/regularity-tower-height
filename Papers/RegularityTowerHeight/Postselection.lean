/- Dot P26-D01, assembled by Miki. Lean pilot by HG coordination and HG Lean. -/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
set_option autoImplicit false
set_option warningAsError true

/- L3. Conditional on the other data, take Ω to be the sign cube.
   horth is the pairwise orthogonality of the centered single-sign responses.
   q may instead see the entire cube. No independent-selection hypothesis. -/
namespace RegularityTowerHeight
open Finset

variable {Ω ι : Type*} (s : Finset Ω) (t : Finset ι)
    (w : Ω → ℝ) (X : ι → Ω → ℝ)

theorem variance_expand
    (horth : ∀ i ∈ t, ∀ j ∈ t, j ≠ i → ∑ a ∈ s, w a * X i a * X j a = 0) :
    ∑ a ∈ s, w a * (∑ i ∈ t, X i a)^2 =
      ∑ i ∈ t, ∑ a ∈ s, w a * (X i a)^2 := by
  classical
  calc
    _ = ∑ a ∈ s, ∑ i ∈ t, ∑ j ∈ t, w a * X i a * X j a := by
      simp_rw [sq, ← mul_sum, ← sum_mul, ← mul_sum, mul_assoc]
    _ = ∑ i ∈ t, ∑ a ∈ s, ∑ j ∈ t, w a * X i a * X j a := sum_comm
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm, sum_eq_single_of_mem i hi (fun j hj hji => horth i hi j hj hji)]
      simp_rw [sq, mul_assoc]

theorem postselection (q : Ω → ℝ) (B r : ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hm : ∑ a ∈ s, w a = 1)
    (hq : ∀ a ∈ s, |q a| ≤ 1)
    (horth : ∀ i ∈ t, ∀ j ∈ t, j ≠ i → ∑ a ∈ s, w a * X i a * X j a = 0)
    (hB : ∀ i ∈ t, ∀ a ∈ s, |X i a| ≤ B)
    (hr : 0 < r) (hbudget : (t.card : ℝ)*B^2 ≤ r^2) :
    -r ≤ ∑ a ∈ s, w a * (q a * ∑ i ∈ t, X i a) := by
  have hv : ∑ a ∈ s, w a * (∑ i ∈ t, X i a)^2 ≤ r^2 := by
    rw [variance_expand s t w X horth]
    refine le_trans ?_ hbudget
    calc
      _ ≤ ∑ _i ∈ t, ∑ a ∈ s, w a * B^2 := by
        refine sum_le_sum fun i hi => sum_le_sum fun a ha =>
          mul_le_mul_of_nonneg_left ?_ (hw a ha)
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hB i hi a ha) 2
      _ = _ := by simp [← sum_mul, hm]

  have h : 0 ≤ ∑ a ∈ s, w a * ((∑ i ∈ t, X i a)^2 +
      r^2 + 2*r*(q a * ∑ i ∈ t, X i a)) := by
    refine sum_nonneg fun a ha => mul_nonneg (hw a ha) ?_
    have hq2 : q a ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hq a ha) 2
    nlinarith [sq_nonneg ((∑ i ∈ t, X i a) + r*q a),
      mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hq2)]
  simp_rw [mul_add, sum_add_distrib, ← sum_mul, hm, one_mul,
    show ∀ u v : ℝ, u * (2*r*v) = 2*r*(u*v) from fun u v => by ring,
    ← mul_sum] at h
  apply le_of_mul_le_mul_left _ hr
  nlinarith

#print axioms variance_expand
#print axioms postselection

/-- L3, lines 117–119. After fixing all other data, each group sees just
one fair sign. The selector may read every sign, including the one being tested. -/
theorem cube_postselection {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    (Y : Fin n → Bool → ℝ) (q : (Fin n → Bool) → ℝ)
    (hY : ∀ i u, 0 ≤ Y i u ∧ Y i u ≤ 1 / (b * n))
    (hq : ∀ a, |q a| ≤ 1) :
    -(1 / (b * Real.sqrt n)) ≤
      ∑ a : Fin n → Bool, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
        (q a * ∑ i : Fin n, (Y i (a i) - (Y i false + Y i true) / 2)) := by
  let w : (Fin n → Bool) → ℝ := fun _ => (Fintype.card (Fin n → Bool) : ℝ)⁻¹
  let X : Fin n → (Fin n → Bool) → ℝ :=
    fun i a => Y i (a i) - (Y i false + Y i true) / 2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : 0 < (Fintype.card (Fin n → Bool) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin n → Bool))
  refine postselection univ univ w X q (1 / (b * n)) (1 / (b * Real.sqrt n))
    (fun _ _ => (inv_pos.mpr hc).le) ?_ (fun a _ => hq a) ?_ ?_
    (one_div_pos.mpr (mul_pos hb (Real.sqrt_pos.mpr hn'))) ?_
  · simp only [w, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  · intro i _ j _ hji
    let flip : (Fin n → Bool) → (Fin n → Bool) :=
      fun a k => if k = i then !(a k) else a k
    have hi : Function.Involutive flip := by
      intro a
      funext k
      by_cases hk : k = i <;> simp [flip, hk]
    let f := fun a => w a * X i a * X j a
    have neg : ∑ a, f (flip a) = -∑ a, f a := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      simp only [f, w, X, flip, ite_true, if_neg hji]
      cases a i <;> simp only [Bool.not_false, Bool.not_true] <;> ring
    have same : ∑ a, f (flip a) = ∑ a, f a := Equiv.sum_comp hi.toPerm f
    change ∑ a, f a = 0
    linarith only [same, neg]
  · intro i _ a _
    obtain ⟨hl, hu⟩ := hY i (a i)
    obtain ⟨hl₀, hu₀⟩ := hY i false
    obtain ⟨hl₁, hu₁⟩ := hY i true
    unfold X
    rw [abs_le]
    constructor <;> linarith
  · rw [card_univ, Fintype.card_fin, div_pow, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt hn'.le]
    apply le_of_eq
    field_simp

#print axioms cube_postselection
end RegularityTowerHeight
