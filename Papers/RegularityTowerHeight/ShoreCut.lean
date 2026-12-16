import Papers.RegularityTowerHeight.ShoreSplit

/- §2.1. Keep one bit per opposite class. Finitely many cuts cost a
multiplicative factor in the number of classes, including empty labels. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m n : ℕ}

theorem Partition.one (X : Type*) [MeasurableSpace X] : Nonempty (Partition X 1) :=
  ⟨⟨fun _ => Set.univ,fun _ => MeasurableSet.univ,
    fun _ => ⟨0,Set.mem_univ _,fun j _ => Subsingleton.elim j 0⟩⟩⟩

theorem Partition.cut (P : Partition X m) {U : Fin m → Fin n → Set X}
    (hu : ∀ i j, MeasurableSet (U i j)) :
    ∃ Q : Partition X (m*2^n), ∀ F : Set X → ℝ,
      (∑ l, F (Q.cell l)) = ∑ i, ∑ w, F (atom (P.cell i) (U i) w) := by
  let S := Fin m × (Fin n → Bool)
  let e : S ≃ Fin (m*2^n) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin])
  let box := fun z : S => atom (P.cell z.1) (U z.1) z.2
  have hs i := atom_split (P.measurable i) (hu i)
  have cov (x : X) : ∃! k, x ∈ box (e.symm k) := by
    obtain ⟨i,hi,hi'⟩ := P.cover x
    have hx := hi
    rw [← (hs i).cover] at hx
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp hx
    refine ⟨e (i,w),by simpa only [e.symm_apply_apply] using (show x ∈ box (e.symm (e (i,w))) by simp only [e.symm_apply_apply];exact hw),?_⟩
    intro k hk
    obtain ⟨⟨j,v⟩,rfl⟩ := e.surjective k
    rw [e.symm_apply_apply] at hk
    have he := hi' j hk.1
    subst j
    have hv : v = w := by
      by_contra h
      exact Set.disjoint_left.mp ((hs i).disjoint h) hk hw
    rw [hv]
  refine ⟨⟨fun k => box (e.symm k),fun k => (hs _).measurable _,cov⟩,fun F => ?_⟩
  change (∑ k, F (box (e.symm k))) = _
  rw [Equiv.sum_comp e.symm (fun j => F (box j)),Fintype.sum_prod_type]

def total (P : Partition X m) (Q : Partition Y n) (F : Set X → Set Y → ℝ) :=
  ∑ i, ∑ j, F (P.cell i) (Q.cell j)

theorem total_swap (P : Partition X m) (Q : Partition Y n) (F : Set X → Set Y → ℝ) :
    total P Q F = total Q P (fun b a => F a b) := sum_comm

theorem total_mass (P : Partition X m) (Q : Partition Y n)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    total P Q (fun a b => μ.real a * ν.real b) = 1 := by
  unfold total
  simp_rw [← mul_sum,Q.split.mass ν,probReal_univ,mul_one]
  rw [P.split.mass μ,probReal_univ]

theorem total_bounds (P : Partition X m) (Q : Partition Y n)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : Set X → Set Y → ℝ} (h : ∀ A B, 0 ≤ F A B ∧ F A B ≤ μ.real A * ν.real B) :
    0 ≤ total P Q F ∧ total P Q F ≤ 1 :=
  ⟨sum_nonneg fun _ _ => sum_nonneg fun _ _ => (h _ _).1,
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => (h _ _).2).trans_eq (total_mass P Q μ ν)⟩

theorem total_rows (P : Partition X m) (Q : Partition Y n) (R : Partition X (m*2^n))
    {U : Fin m → Fin n → Set X}
    (hr : ∀ F : Set X → ℝ,
      (∑ l, F (R.cell l)) = ∑ i, ∑ w, F (atom (P.cell i) (U i) w))
    (F : Set X → Set Y → ℝ) (G : Fin m → Fin n → ℝ)
    (h : ∀ i j, G i j ≤ ∑ w, F (atom (P.cell i) (U i) w) (Q.cell j)) :
    (∑ i, ∑ j, G i j) ≤ total R Q F := by
  unfold total
  rw [hr (fun A => ∑ j, F A (Q.cell j))]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm (s := (univ : Finset (Fin n → Bool)))]
  exact sum_le_sum fun j _ => h i j

end Shores

#print axioms Shores.Partition.cut
#print axioms Shores.total_bounds
#print axioms Shores.total_rows
end
end RegularityTowerHeight
