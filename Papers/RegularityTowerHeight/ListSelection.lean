import Papers.RegularityTowerHeight.GroupProbe
import Papers.RegularityTowerHeight.Selector
import Papers.RegularityTowerHeight.ListError
import Papers.RegularityTowerHeight.RestrictEvent

/- v2 §§3.5–4.2. Restrict the whole class to a selected part of a valid slice. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] {T H : Type*} {s : ℕ}
    {μ : X → ℝ} (P : SitePrediction μ (Fin s)) (L : X → T) {τ c : ℝ}

def restrict (E : P.part.Label → X → Prop) (h : ∀ i x, E i x → P.core i x) : Selection P where
  test := fun i x => flag (E i x)
  range := fun _ _ => flag_bounds _
  support := fun i x hx => h i x (by by_contra he;simp [flag,he] at hx)

variable (E : P.part.Label → X → Prop) (h : ∀ i x, E i x → P.core i x)

theorem restrict_mass (i) :
    (restrict P E h).mass i = event (P.part.post i) (E i) := rfl

theorem restrict_total :
    (restrict P E h).total = 3/2 * volume P.part.weight (fun i => event (P.part.post i) (E i)) := by
  rw [Selection.sum_mass]
  simp only [volume,Selection.weight,restrict_mass,mul_sum,mul_assoc]

theorem restrict_zero (i x) (hx : (restrict P E h).atom i x ≠ 0) : E i x := by
  by_contra hn
  simp [Selection.atom,restrict,flag,hn] at hx

theorem restrict_group (G : X → H) (i) (t : H) :
    groupMass ((restrict P E h).atom i) G t =
      event (P.part.post i) (fun x => E i x ∧ G x = t) := by
  simp only [groupMass,event,Selection.atom,restrict,flag_and,volume,mul_assoc]

theorem restrict_load (i) (t : T) :
    groupMass ((restrict P E h).atom i) L t ≤ P.load L i t := by
  rw [restrict_group]
  exact (P.part.conditional i).event_mono fun x hx => ⟨h i x hx.1,hx.2⟩

theorem group_le_one (A : Selection P) (G : X → H) (i) (t : H) :
    groupMass (A.atom i) G t ≤ 1 :=
  le_trans (sum_le_sum fun x _ => mul_le_of_le_one_right (A.atom_pos i x) (flag_bounds _).2)
    (A.mass_range i).2

theorem slice_group {i : P.part.Label} (hi : P.valid i) (t : T) :
    groupMass (givenEvent (P.part.post i) (P.slice i)) L t =
      P.load L i t / event (P.part.post i) (P.slice i) := by
  simp only [groupMass,givenEvent,SitePrediction.load,SitePrediction.core,hi,true_and,
    event,flag_and,volume,div_mul_eq_mul_div,← sum_div,mul_assoc]
end V2

#print axioms V2.restrict_total
#print axioms V2.restrict_group
#print axioms V2.restrict_load
#print axioms V2.group_le_one
#print axioms V2.slice_group
end
end RegularityTowerHeight
