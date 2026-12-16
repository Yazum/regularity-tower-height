import Papers.RegularityTowerHeight.Weights
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Units.Equiv

/- U2: uniform random permutation of the padded list. -/
namespace RegularityTowerHeight
open Finset
noncomputable section

variable {L r : ℕ}

abbrev PermL (L : ℕ) := Equiv.Perm (Fin L)
def permLaw (L : ℕ) (_ : PermL L) := (Fintype.card (PermL L) : ℝ)⁻¹

theorem perm_marginal (f : Fin L → ℝ) (i : Fin L) :
    volume (permLaw L) (fun σ => f (σ i)) = (∑ j, f j) / L := by
  have he (j : Fin L) :
      (∑ σ : PermL L, f (σ i)) = ∑ σ : PermL L, f (σ j) := by
    have hs := Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun σ : PermL L => f (σ i))
    simpa using hs.symm
  have h : (L : ℝ) * (∑ σ : PermL L, f (σ i)) =
      (Fintype.card (PermL L) : ℝ) * ∑ j, f j := by
    calc
      _ = ∑ _j : Fin L, ∑ σ : PermL L, f (σ i) := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ = ∑ j : Fin L, ∑ σ : PermL L, f (σ j) := sum_congr rfl fun j _ => he j
      _ = _ := by
        rw [sum_comm]
        simp_rw [show ∀ σ : PermL L, ∑ j, f (σ j) = ∑ j, f j from fun σ => Equiv.sum_comp σ f]
        rw [sum_const,card_univ,nsmul_eq_mul]
  have hL : (L:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have hp : (Fintype.card (PermL L) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (PermL L)).ne'
  unfold volume permLaw
  rw [← mul_sum]
  field_simp
  linarith only [h]

theorem permuted_slots (hr : 0 < r) (hL : 2 * 2^r ≤ L) :
    ∃ (b : ℝ) (w : Fin L → ℝ), 0 < b ∧ (L:ℝ)⁻¹ ≤ b ∧
      (∀ f : ℝ → ℝ, (∑ i, f (w i)) = ∑ j : Slot L r, f (slotWeight b j)) ∧
      Shuffle (permLaw L) (fun σ i => w (σ i)) r b (2 / ((L:ℝ)*r)) := by
  obtain ⟨b,hb,hl,ht,hc⟩ := slot_law hr hL
  let e : Fin L ≃ Slot L r := Fintype.equivOfCardEq
    ((Fintype.card_fin L).trans (slot_card hr L).symm)
  have hp : 0 < (Fintype.card (PermL L) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (PermL L))
  refine ⟨b,fun i => slotWeight b (e i),hb,hl,fun f => Equiv.sum_comp e (fun x => f (slotWeight b x)),
    fun _ => (inv_pos.mpr hp).le,?_,fun σ i => slot_level b (e (σ i)),?_,?_⟩
  · unfold permLaw
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']
  · intro σ
    exact (Equiv.sum_comp (σ.trans e) (slotWeight b)).trans ht
  · intro i j
    rw [perm_marginal (fun k => charge b (slotWeight b (e k)) j) i,
      Equiv.sum_comp e (fun x => charge b (slotWeight b x) j)]
    rw [mul_comm (L:ℝ),← div_div]
    exact div_le_div_of_nonneg_right (hc j) (Nat.cast_nonneg _)

/-- U2 for any finite family of finite weighted tables. The range hypothesis
on test functions is part of Admissible. The supremum precedes the mean. -/
theorem U2 {X Y : Type*} [Fintype X] [Fintype Y]
    (hr : 0 < r) (hL : 2 * 2^r ≤ L) :
    ∃ (b : ℝ) (w : Fin L → ℝ), 0 < b ∧ (L:ℝ)⁻¹ ≤ b ∧
      (∀ f : ℝ → ℝ, (∑ i, f (w i)) = ∑ j : Slot L r, f (slotWeight b j)) ∧
      Shuffle (permLaw L) (fun σ i => w (σ i)) r b (2 / ((L:ℝ)*r)) ∧
      ∀ (μ : Fin L → X → ℝ) (ν : Fin L → Y → ℝ) (D : Fin L → X × Y → ℝ),
      (∀ i x, 0 ≤ μ i x) → (∀ i y, 0 ≤ ν i y) → ∀ δ : ℝ, 0 < δ →
      mean₂ (permLaw L) (fun σ τ => supremumResponse μ ν D δ
        (fun i => w (σ i)) (fun i => w (τ i)) ^ 2) ≤
        32768 * δ^2 / ((L:ℝ)*r)^2 * energy μ ν D := by
  obtain ⟨b,w,hb,hl,he,h⟩ := permuted_slots hr hL
  refine ⟨b,w,hb,hl,he,h,?_⟩
  intro μ ν D hμ hν δ hδ
  refine (independent_bound D hμ hν h hδ hb (by positivity)).trans_eq ?_
  rw [div_pow]
  ring

#print axioms permuted_slots
#print axioms U2
end
end RegularityTowerHeight
