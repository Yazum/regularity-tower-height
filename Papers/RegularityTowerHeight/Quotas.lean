import Papers.RegularityTowerHeight.Placement
import Papers.RegularityTowerHeight.Specification

/- U5. Prescribe lower quotas in every weak cell and still partition the
actual vertices into equally many nonempty parts of the two allowed sizes. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J]

theorem cell_disjoint (P : Cells X) (i j : P.parts) (x : X)
    (hi : x ∈ i.val) (hj : x ∈ j.val) : i = j :=
  Subtype.ext ((P.part_eq_of_mem i.property hi).symm.trans (P.part_eq_of_mem j.property hj))

theorem move_equipartition (P : Cells X) (hp : P.IsEquipartition) (σ : Equiv.Perm X) :
    ∃ Q : Cells X, Q.IsEquipartition ∧
      ∃ e : P.parts ≃ Q.parts, ∀ i, (e i).val = i.val.map σ.toEmbedding := by
  let Q := splitBy fun x => P.part (σ.symm x)
  have hq (x : X) : Q.part (σ x) = (P.part x).map σ.toEmbedding := by
    ext y
    obtain ⟨z,rfl⟩ := σ.surjective y
    rw [show σ z ∈ (P.part x).map σ.toEmbedding ↔ z ∈ P.part x from mem_map' σ.toEmbedding]
    rw [P.mem_part_iff_part_eq_part (mem_univ z) (mem_univ x)]
    simp only [Q,split_mem,Equiv.symm_apply_apply,eq_comm]
  have hm (i : P.parts) : i.val.map σ.toEmbedding ∈ Q.parts := by
    obtain ⟨x,hx⟩ := label_surj P i
    rw [← hx]
    change (P.part x).map σ.toEmbedding ∈ Q.parts
    rw [← hq]
    exact Q.part_mem.mpr (mem_univ _)
  let f := fun i : P.parts => (⟨i.val.map σ.toEmbedding,hm i⟩ : Q.parts)
  have hi : Function.Injective f := by
    intro i j h
    exact Subtype.ext (σ.finsetCongr.injective (congrArg Subtype.val h))
  have he : Function.Surjective f := by
    intro t
    obtain ⟨x,rfl⟩ := label_surj Q t
    obtain ⟨y,rfl⟩ := σ.surjective x
    exact ⟨label P y,Subtype.ext (hq y).symm⟩
  let e := Equiv.ofBijective f ⟨hi,he⟩
  refine ⟨Q,?_,e,fun _ => rfl⟩
  have hc : Q.parts.card = P.parts.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e.symm
  rw [Finpartition.isEquipartition_iff_card_parts_eq_average,hc]
  intro t ht
  obtain ⟨i,hi⟩ := he ⟨t,ht⟩
  have ha : i.val.map σ.toEmbedding = t := congrArg Subtype.val hi
  rw [← ha,card_map]
  exact hp.card_parts_eq_average i.property

theorem quotas (H : Cells X) (a : H.parts → J → ℕ)
    (hJ : 0 < Fintype.card J) (hn : Fintype.card J ≤ Fintype.card X)
    (hr : ∀ i, ∑ j, a i j ≤ i.val.card)
    (hc : ∀ j, ∑ i, a i j ≤ Fintype.card X / Fintype.card J) :
    ∃ P : Cells X, P.IsEquipartition ∧ ∃ e : J ≃ P.parts,
      ∀ i j, a i j ≤ (i.val ∩ (e j).val).card := by
  obtain ⟨P,hp,hsize⟩ := Finpartition.exists_equipartition_card_eq (univ : Finset X)
    hJ.ne' (by simpa using hn)
  let e : J ≃ P.parts := Fintype.equivOfCardEq (by rw [Fintype.card_coe,hsize])
  have hd (j : J) : ∑ i, a i j ≤ (e j).val.card :=
    (hc j).trans (by simpa only [card_univ,hsize] using hp.average_le_card_part (e j).property)
  obtain ⟨σ,hσ⟩ := place (fun i : H.parts => i.val) (fun j => (e j).val) a
    (cell_disjoint H) (fun j k x u v => e.injective (cell_disjoint P _ _ x u v)) hr hd
  obtain ⟨Q,hq,r,he⟩ := move_equipartition P hp σ
  exact ⟨Q,hq,e.trans r,fun i j => by rw [Equiv.trans_apply,he];exact hσ i j⟩

#print axioms move_equipartition
#print axioms quotas
end
end RegularityTowerHeight
