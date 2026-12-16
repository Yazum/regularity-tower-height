import Papers.RegularityTowerHeight.SiteChoice

/- v2 §§3.5 and 4.1. Cardinality and orientation of a region assigned by residue. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {H m : ℕ}

abbrev Residue (H : ℕ) {m : ℕ} (c : Fin m) := {i : Fin H // i.val % m = c.val}

def color [NeZero m] (i : Fin H) : Fin m := ⟨i.val % m,Nat.mod_lt _ (NeZero.pos m)⟩

def here [NeZero m] (i : Fin H) : Residue H (color (m := m) i) := ⟨i,rfl⟩

theorem color_parity [NeZero m] (hm : 2 ∣ m) (i : Fin H) :
    (color (m := m) i).val % 2 = i.val % 2 := Nat.mod_mod_of_dvd _ hm

theorem residue_size (c : Fin m) : Fintype.card (Residue H c) ≤ H/m+1 := by
  let f := fun i : Residue H c => (⟨i.val.val / m,
    Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt i.val.isLt))⟩ : Fin (H/m+1))
  have hf : Function.Injective f := by
    intro i j h
    have he : i.val.val / m = j.val.val / m := congrArg Fin.val h
    apply Subtype.ext
    apply Fin.ext
    have hi := Nat.mod_add_div i.val.val m
    have hj := Nat.mod_add_div j.val.val m
    rw [i.property,he] at hi
    rw [j.property] at hj
    exact hi.symm.trans hj
  simpa using Fintype.card_le_of_injective f hf

theorem residue_bound (c : Fin m) :
    (Fintype.card (Residue H c):ℝ) * m ≤ (H:ℝ) + m := by
  have hk := Nat.mul_le_mul_right m (residue_size (H := H) c)
  rw [add_mul,one_mul] at hk
  exact_mod_cast hk.trans (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
end V2

#print axioms V2.color_parity
#print axioms V2.residue_size
#print axioms V2.residue_bound
end
end RegularityTowerHeight
