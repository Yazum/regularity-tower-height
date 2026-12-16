import Papers.RegularityTowerHeight.ShoreCut

/- v2 §2.1. The new labels genuinely refine the earlier measurable partition. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {Y : Type*} [MeasurableSpace Y] {m n r : ℕ}

def Refines (R : Partition Y r) (Q : Partition Y n) :=
  ∀ k, ∃ j, R.cell k ⊆ Q.cell j

theorem Refines.trans {R : Partition Y r} {Q : Partition Y n} {P : Partition Y m}
    (h : Refines R Q) (k : Refines Q P) : Refines R P := by
  intro i
  obtain ⟨j,hj⟩ := h i
  obtain ⟨l,hl⟩ := k j
  exact ⟨l,hj.trans hl⟩

theorem atoms_refine (Q : Partition Y n) (R : Partition Y (n*2^m))
    {U : Fin n → Fin m → Set Y}
    (hr : ∀ F : Set Y → ℝ,
      (∑ l, F (R.cell l)) = ∑ j, ∑ w, F (atom (Q.cell j) (U j) w)) : Refines R Q := by
  let F := fun A : Set Y => if ∃ j, A ⊆ Q.cell j then (0:ℝ) else 1
  have ha (j w) : F (atom (Q.cell j) (U j) w) = 0 :=
    if_pos ⟨j,fun _ hx => hx.1⟩
  have hs := hr F
  simp only [ha,sum_const_zero] at hs
  intro i
  by_contra hi
  have hh : F (R.cell i) ≤ 0 :=
    (single_le_sum (f := fun k => F (R.cell k)) (fun k _ => by dsimp only [F]; split <;> norm_num)
      (mem_univ i)).trans_eq hs
  norm_num [F,hi] at hh
end Measured
end V2

#print axioms V2.Measured.Refines.trans
#print axioms V2.Measured.atoms_refine
end
end RegularityTowerHeight
