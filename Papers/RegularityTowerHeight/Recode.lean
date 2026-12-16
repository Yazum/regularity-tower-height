import Papers.RegularityTowerHeight.RealSeats

/- Represent each observed class by the floor of its ideal multiplicity. Only the spare labels may disagree. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X J : Type*} [MeasurableSpace X] [Fintype J] {μ : Measure X}
    [IsProbabilityMeasure μ] {π : X → J} {m : ℕ}

theorem recode (hμ : Divisible μ) (hπ : Visible π) [Nonempty J] (hm : 0 < m) :
    ∃ (E : EqualLabels μ (Colour m (lump μ π Set.univ)) m)
      (g : Colour m (lump μ π Set.univ) → J) (B : Set X), MeasurableSet B ∧
      μ.real B ≤ (Fintype.card J:ℝ)/m ∧ ∀ x ∉ B, g (E.key x) = π x := by
  let p := lump μ π Set.univ
  have hp : Law p := ⟨fun i => measureReal_nonneg,
    (label_size hπ _ MeasurableSet.univ).trans probReal_univ⟩
  let K := fun j i : J => if i = j then (1:ℝ) else 0
  have hk (j) : Law (K j) :=
    ⟨fun i => by unfold K;split <;> norm_num,by simp [K]⟩
  have h (i) : RegularityTowerHeight.volume p (fun j => K j i) = lump μ π Set.univ i := by
    simp [RegularityTowerHeight.volume,K,p]
  obtain ⟨E,he⟩ := realize hμ hπ hp hk hm h
  let g : Colour m p → J := Sum.elim (fun s => s.1) (fun _ => Classical.arbitrary J)
  let B := {x | g (E.key x) ≠ π x}
  have hB : MeasurableSet B := by
    have hb : B = ⋃ s, ({x | E.key x = s} \ {x | π x = g s}) := by
      ext x
      simp [B,ne_comm]
    rw [hb]
    exact MeasurableSet.iUnion fun _ => (E.visible _).diff (hπ _)
  refine ⟨E,g,B,hB,?_,fun x hx => not_ne_iff.mp hx⟩
  rw [← label_size E.visible B hB,Fintype.sum_sum_type]
  have hu (s : Pure m p) : lump μ E.key B (.inl s) = 0 := by
    let S := {x | E.key x = Sum.inl s}
    have he' : μ.real (fibre π S s.1) = 1/m := by
      have hh := congrFun (he s) s.1
      simpa only [K,ite_true,lump] using hh
    have ht : fibre E.key B (.inl s) = S \ fibre π S s.1 := by
      ext x
      simp only [fibre,Set.mem_setOf_eq,Set.mem_diff,S,B]
      by_cases hx : E.key x = Sum.inl s
      · simp [hx,g,ne_comm]
      simp [hx]
    rw [lump,ht,measureReal_diff (fun _ hx => hx.1) ((hπ.split (E.visible _)).measurable _),
      he',show μ.real S = _ from E.equal _,sub_self]
  simp_rw [hu,sum_const_zero,zero_add]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hs (i : Fin (spare m p)) : lump μ E.key B (.inr i) ≤ 1/m :=
    (measureReal_mono (show fibre E.key B (.inr i) ⊆ {x | E.key x = Sum.inr i}
      from fun _ hx => hx.2)).trans_eq (E.equal _)
  refine (sum_le_sum fun i _ => hs i).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (spare_le hp m)) hm'.le
end Measured
end V2

#print axioms V2.Measured.recode
end
end RegularityTowerHeight
