import Papers.RegularityTowerHeight.OrdinaryRegion

/- v2 §4.1. Order each block by its L ordinary positions followed by one reset. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {L V : ℕ}

theorem block_end (L : ℕ) (b : Fin V) : b.val*(L+1)+L < V*(L+1) := by
  have h := Nat.mul_le_mul_right (L+1) b.isLt
  rw [Nat.succ_mul] at h
  omega

def slot (t : Fin L) (b : Fin V) : Fin (V*(L+1)) :=
  ⟨b.val*(L+1)+t.val,lt_trans (Nat.add_lt_add_left t.isLt _) (block_end L b)⟩

def turn (L : ℕ) (b : Fin V) : Fin (V*(L+1)) :=
  ⟨b.val*(L+1)+L,block_end L b⟩

def boundary (L : ℕ) (b : Fin (V+1)) : Fin (V*(L+1)+1) :=
  ⟨b.val*(L+1),Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ b.isLt))⟩

def position (L : ℕ) (b : Fin V) (t : ℕ) : Fin (V*(L+1)+1) :=
  ⟨b.val*(L+1)+min t L,Nat.lt_succ_of_le
    ((Nat.add_le_add_left (min_le_right t L) _).trans (block_end L b).le)⟩

theorem start_position (b : Fin V) :
    position L b 0 = boundary L b.castSucc := by
  ext
  simp [position,boundary]

theorem final_position (b : Fin V) : position L b L = (turn L b).castSucc := by
  ext
  simp [position,turn]

theorem next_position (b : Fin V) : (turn L b).succ = boundary L b.succ := by
  ext
  simp [turn,boundary,Nat.succ_mul,Nat.add_assoc]

theorem before_slot (b : Fin V) (t : Fin L) :
    position L b t.val = (slot t b).castSucc := by
  ext
  simp [position,slot]

theorem after_slot (b : Fin V) (t : Fin L) :
    position L b (t.val+1) = (slot t b).succ := by
  ext
  simp [position,slot,Nat.add_assoc]

theorem spaced_slot (t : Fin L) : Spaced (slot (V := V) t) := by
  intro i l hil
  have h (x y : Fin V) (hxy : x < y) : (slot t x).val+1 < (slot t y).val := by
    have hh := Nat.mul_le_mul_right (L+1) (show x.val+1 ≤ y.val from hxy)
    rw [Nat.succ_mul] at hh
    simp only [slot]
    omega
  exact (lt_or_gt_of_ne hil).imp (h i l) (h l i)

theorem turn_inj (L : ℕ) : Function.Injective (turn (V := V) L) := by
  intro i j he
  have hx := congrArg Fin.val he
  simp only [turn,Nat.add_right_cancel_iff] at hx
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hx)
end V2

#print axioms V2.spaced_slot
#print axioms V2.turn_inj
#print axioms V2.next_position
end
end RegularityTowerHeight
