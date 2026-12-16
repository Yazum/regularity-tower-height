import Papers.RegularityTowerHeight.Witness
import Papers.RegularityTowerHeight.Layer
import Mathlib.Algebra.BigOperators.Field

/- U3–U4. Conditional laws on nonempty cells. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem Finer.card {P Q : Cells X} (h : Finer Q P) : P.parts.card ≤ Q.parts.card := by
  apply Finpartition.card_mono
  intro t ht
  obtain ⟨x,hx⟩ := Q.nonempty_of_mem_parts ht
  refine ⟨P.part x,P.part_mem.mpr (mem_univ x),?_⟩
  intro y hy
  exact (P.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x)).mpr
    (h ((Q.part_eq_of_mem ht hy).trans (Q.part_eq_of_mem ht hx).symm))

def cond (P : Cells X) (x y : X) : ℝ :=
  if y ∈ P.part x then (↑(P.part x).card : ℝ)⁻¹ else 0

theorem cond_nonneg (P : Cells X) (x y : X) : 0 ≤ cond P x y := by
  unfold cond
  split <;> positivity

theorem cond_symmetric (P : Cells X) (x y : X) : cond P x y = cond P y x := by
  unfold cond
  simp only [P.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x),
      P.mem_part_iff_part_eq_part (mem_univ x) (mem_univ y)]
  by_cases h : P.part x = P.part y
  · simp [h]
  · simp [h,Ne.symm h]

theorem cond_sum (P : Cells X) (x : X) (f : X → ℝ) :
    (∑ y, cond P x y * f y) = project P f x := by
  unfold cond project average
  simp only [ite_mul,zero_mul,← sum_filter,← mul_sum]
  rw [show univ.filter (fun y => y ∈ P.part x) = P.part x by ext; simp,div_eq_inv_mul]

theorem cond_total (P : Cells X) (x : X) : ∑ y, cond P x y = 1 := by
  have hc : 0 < ((P.part x).card : ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨x,P.mem_part (mem_univ x)⟩)
  have h := cond_sum P x (fun _ => 1)
  simpa [project,average, hc.ne'] using h

theorem cond_mix (P : Cells X) (y : X) :
    ∑ x, uniform X x * cond P x y = uniform X y := by
  unfold uniform
  rw [← mul_sum]
  simp_rw [show ∀ x, cond P x y = cond P y x from fun x => cond_symmetric P x y]
  rw [cond_total,mul_one]

omit [DecidableEq X] [DecidableEq Y] in
theorem uniform_product (z : X × Y) :
    uniform (X × Y) z = uniform X z.1 * uniform Y z.2 := by
  rw [uniform,Fintype.card_prod,Nat.cast_mul,mul_inv]
  rfl

theorem cond_product (P : Cells X) (Q : Cells Y) (z w : X × Y) :
    cond (blocks P Q) z w = cond P z.1 w.1 * cond Q z.2 w.2 := by
  simp only [cond,blocks_part,mem_product,card_product,Nat.cast_mul,mul_inv]
  split_ifs <;> simp_all

theorem project_pair_sum (P : Cells X) (Q : Cells Y) (z : X × Y) (f : X × Y → ℝ) :
    project (blocks P Q) f z = ∑ w, tensor (cond P z.1) (cond Q z.2) w * f w := by
  rw [← cond_sum]
  simp only [cond_product,tensor]

theorem mean_project (P : Cells X) (f : X → ℝ) :
    volume (uniform X) (project P f) = volume (uniform X) f := by
  have hg : constantOn P (fun _ => 1) := fun _ _ _ => rfl
  simpa only [pair,dot,mul_one,volume] using pair_project P f (fun _ => 1) hg

theorem project_of_constant {P : Cells X} {f : X → ℝ} (hf : constantOn P f) (x : X) :
    project P f x = f x := by
  have hc : 0 < ((P.part x).card : ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨x,P.mem_part (mem_univ x)⟩)
  have hh : ∑ y ∈ P.part x, f y = ∑ _y ∈ P.part x, f x :=
    sum_congr rfl fun y hy => hf ((P.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x)).mp hy)
  rw [project,average,hh,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hc.ne']

#print axioms cond_mix
#print axioms mean_project
end
end RegularityTowerHeight
