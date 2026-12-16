import Papers.RegularityTowerHeight.Posterior
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Nat.Log

/- v2 §2.3. Uniform mass on 2^j consecutive indices in the cyclic group of order L. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
def scales (L : ℕ) := Nat.log 2 L + 1

abbrev Draws (L : ℕ) := Fin (scales L) × Fin L

variable {L : ℕ} [NeZero L]

theorem length_le (j : Fin (scales L)) : 2^j.val ≤ L :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ j.isLt)).trans
    (Nat.pow_log_le_self 2 (NeZero.ne L))

def window (j : Fin (scales L)) : Finset (Fin L) :=
  univ.image fun t : Fin (2^j.val) => (⟨t.val,t.isLt.trans_le (length_le j)⟩ : Fin L)

theorem window_card (j : Fin (scales L)) : (window j).card = 2^j.val := by
  unfold window
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  intro i l he
  exact Fin.ext (congrArg (fun x : Fin L => x.val) he)

def pulseWeight (j : Fin (scales L)) (i : Fin L) : ℝ :=
  if i ∈ window j then 1 / 2^j.val else 0

def cyclic (w : Draws L) (i : Fin L) : ℝ := pulseWeight w.1 (i-w.2)

theorem pulse_sum (j : Fin (scales L)) : ∑ i, pulseWeight j i = 1 := by
  unfold pulseWeight
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,window_card]
  push_cast
  field_simp

theorem cyclic_law (w : Draws L) : Law (cyclic w) := by
  refine ⟨fun i => ?_,?_⟩
  · unfold cyclic pulseWeight
    split <;> positivity
  exact (Equiv.sum_comp (Equiv.subRight w.2) (pulseWeight w.1)).trans (pulse_sum w.1)

theorem cyclic_start (j : Fin (scales L)) (i : Fin L) :
    ∑ t : Fin L, cyclic (j,t) i = 1 :=
  (Equiv.sum_comp (Equiv.subLeft i) (pulseWeight j)).trans (pulse_sum j)

theorem cyclic_values (w : Draws L) (i : Fin L) :
    cyclic w i = 0 ∨ cyclic w i = 1 / 2^w.1.val := by
  unfold cyclic pulseWeight
  split <;> simp
end V2

#print axioms V2.length_le
#print axioms V2.cyclic_law
#print axioms V2.cyclic_start
#print axioms V2.cyclic_values
end
end RegularityTowerHeight
