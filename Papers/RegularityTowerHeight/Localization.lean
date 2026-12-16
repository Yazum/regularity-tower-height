import Papers.RegularityTowerHeight.Refresh

/- v2 §§3.3–3.4. Restrict and rescale a finite measure over one or two uniform site spaces. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y J K : Type*} [Fintype X] [Fintype Y] [Fintype J] [Fintype K] {s : ℕ}

/-- Finite disintegration over a uniform base. The input weights need not have mass one. -/
def over (p : X → ℝ) (z : X → J) (i : J) (x : X) :=
  (Fintype.card J:ℝ)*p x*flag (z x = i)

theorem over_sum [Nonempty J] (p : X → ℝ) (z : X → J) (f : J → X → ℝ) :
    volume (uniform J) (fun i => volume (over p z i) (f i)) =
      volume p (fun x => f (z x) x) := by
  have hp : (Fintype.card J:ℝ) ≠ 0 := by positivity
  simp only [volume,mul_sum,over,uniform]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp [flag,← mul_assoc,hp]

theorem over_pair [Nonempty J] [Nonempty K] (p : X → ℝ) (q : Y → ℝ)
    (a : X → J) (b : Y → K) (f : J × K → X × Y → ℝ) :
    volume (uniform (J × K)) (fun u =>
      volume (tensor (over p a u.1) (over q b u.2)) (f u)) =
      volume (tensor p q) (fun z => f (a z.1,b z.2) z) := by
  have he (u : J × K) :
      tensor (over p a u.1) (over q b u.2) =
        over (tensor p q) (fun z => (a z.1,b z.2)) u := by
    rcases u with ⟨i,j⟩
    funext z
    simp only [tensor,over,Fintype.card_prod,Nat.cast_mul,Prod.mk.injEq,flag_and]
    ring
  simp_rw [he]
  exact over_sum _ _ f

theorem localize [Nonempty J] [Nonempty K] {p : X → ℝ} {q : Y → ℝ} {a : X → J} {b : Y → K}
    {D : X × Y → ℝ} {r : ℝ} (C : J × K → ℝ) (hc : Bounded C)
    (h : ∀ i j, |volume (tensor (over p a i) (over q b j)) D| ≤ r) :
    |volume (tensor p q) (fun z => C (a z.1,b z.2) * D z)| ≤ r := by
  rw [← over_pair p q a b (fun u z => C u * D z)]
  have hw := unifLaw (J × K)
  have hh (u : J × K) :
      |volume (tensor (over p a u.1) (over q b u.2)) (fun z => C u * D z)| ≤ r := by
    rw [vol_smul,abs_mul,abs_of_nonneg (hc _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc _).2).trans (h _ _)
  rw [abs_le]
  exact ⟨(hw.const (-r)).symm.trans_le (hw.mono fun u => (abs_le.mp (hh u)).1),
    (hw.mono fun u => (abs_le.mp (hh u)).2).trans_eq (hw.const _)⟩
end V2

#print axioms V2.over_sum
#print axioms V2.over_pair
#print axioms V2.localize
end
end RegularityTowerHeight
