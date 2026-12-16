import Papers.RegularityTowerHeight.SelectorMarginal
import Papers.RegularityTowerHeight.Postselection
import Papers.RegularityTowerHeight.Rooms

/- v2 §3.4. Sign averaging by coordinate flips, valid for arbitrary column selection. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Real
variable {Y : Type*} [Fintype Y] {s : ℕ} {ν : Y → ℝ} {Q : SitePrediction ν (Fin s)}

structure SignFlips (Q : SitePrediction ν (Fin s)) where
  flip : Fin s → Equiv.Perm Y
  twice : ∀ i y, flip i (flip i y) = y
  commute : ∀ i j y, flip i (flip j y) = flip j (flip i y)
  weight : ∀ i y, bodyLaw Q (flip i y) = bodyLaw Q y
  site : ∀ i y, Q.site (flip i y) = Q.site y

namespace SignFlips
variable (R : SignFlips Q) (F : Fin s → Y → ℝ)

def Alternates : Prop :=
  (∀ i y, F i (R.flip i y) = -F i y) ∧
  (∀ i j, j ≠ i → ∀ y, F j (R.flip i y) = F j y)

theorem orthogonal (h : R.Alternates F) (i j : Fin s) (hij : j ≠ i) :
    (∑ y, bodyLaw Q y * F i y * F j y) = 0 := by
  have hs := Equiv.sum_comp (R.flip i) (fun y => bodyLaw Q y * F i y * F j y)
  simp only [R.weight,h.1,h.2 i j hij,mul_neg,neg_mul,sum_neg_distrib] at hs
  linarith

theorem selected_sum [NeZero s] (B : Selection Q) (h : R.Alternates F)
    (hm : event ν Q.body = 2/3) (hf : ∀ z y, |F z y| ≤ 1/(s:ℝ)) :
    |volume B.marginal (fun y => ∑ z, F z y)| ≤ 1/sqrt s := by
  have hs : (0:ℝ) < s := by exact_mod_cast NeZero.pos s
  have hr := one_div_pos.mpr (sqrt_pos.mpr hs)
  have hc : ((univ : Finset (Fin s)).card : ℝ) * (1/(s:ℝ))^2 ≤ (1/sqrt s)^2 := by
    rw [card_univ,Fintype.card_fin,div_pow,div_pow,sq_sqrt hs.le]
    exact le_of_eq (by field_simp)
  have hw := body_law hm
  have hh := postselection univ univ (bodyLaw Q) F
  have aux (u : Y → ℝ) (hu : ∀ y, |u y| ≤ 1) :
      -(1/sqrt s) ≤ volume (bodyLaw Q) (fun y => u y * ∑ z, F z y) :=
    hh u _ _ (fun y _ => hw.pos y) hw.total (fun y _ => hu y)
      (fun i _ j _ hij => R.orthogonal F h i j hij) (fun z _ y _ => hf z y) hr hc
  obtain ⟨q,hq,hq'⟩ := sub_test B.marginal_range
  have hu (y) : |q y| ≤ 1 := by rw [abs_of_nonneg (hq y).1];exact (hq y).2
  have h₁ := aux q hu
  have h₂ := aux (fun y => -q y) (fun y => by rw [abs_neg];exact hu y)
  simp only [volume,neg_mul,mul_neg,← mul_assoc,hq',sum_neg_distrib] at h₁ h₂
  exact abs_le.mpr ⟨h₁,neg_le_neg_iff.mp h₂⟩

end SignFlips
end V2

#print axioms V2.SignFlips.orthogonal
#print axioms V2.SignFlips.selected_sum
end
end RegularityTowerHeight
