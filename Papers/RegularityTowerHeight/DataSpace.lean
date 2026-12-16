import Papers.RegularityTowerHeight.Refresh
import Papers.RegularityTowerHeight.SiteData

/- §§3.1 and 3.5. One uniform finite product with two body lanes and one word-reading lane. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
abbrev Header (s ℓ : ℕ) (R : Type*) := Fin 3 × Fin ℓ × Fin s × R
abbrev DataSpace (s ℓ : ℕ) (R Z : Type*) := Header s ℓ R × Z

namespace DataSpace
variable {s ℓ : ℕ} {R Z : Type*} [Fintype R] [Fintype Z] [Nonempty R] [Nonempty Z]
    [NeZero s] [NeZero ℓ]

def body (x : DataSpace s ℓ R Z) := x.1.1 ≠ 0
def site (x : DataSpace s ℓ R Z) := x.1.2.2.1
def bit (x : DataSpace s ℓ R Z) := x.1.2.1
def marker (k : Fin ℓ) (x : DataSpace s ℓ R Z) := ¬body x ∧ bit x = k

omit [NeZero s] [NeZero ℓ] in
theorem lane (f : Fin 3 → Fin ℓ → Fin s → Prop) :
    event (uniform (DataSpace s ℓ R Z)) (fun x => f x.1.1 (bit x) (site x)) =
      volume (uniform (Fin 3)) (fun j => volume (uniform (Fin ℓ))
        (fun k => event (uniform (Fin s)) (f j k))) := by
  rw [event,uniform_prod]
  simp only [bit,site,(unifLaw Z).const]
  rw [uniform_prod]
  simp_rw [uniform_prod (X := Fin ℓ),uniform_prod (X := Fin s),(unifLaw R).const]
  rfl

theorem body_mass : event (uniform (DataSpace s ℓ R Z)) body = 2/3 := by
  refine (lane (R := R) (Z := Z) (fun j (_ : Fin ℓ) (_ : Fin s) => j ≠ 0)).trans ?_
  simp only [event,(unifLaw (Fin s)).const,(unifLaw (Fin ℓ)).const]
  simp [flag,volume,uniform,Fin.sum_univ_three]
  ring

omit [NeZero ℓ] in
theorem marker_mass (k : Fin ℓ) :
    event (uniform (DataSpace s ℓ R Z)) (marker k) = 1/(3*ℓ) := by
  have h := lane (R := R) (Z := Z)
    (fun j (i : Fin ℓ) (_ : Fin s) => ¬j ≠ 0 ∧ i = k)
  unfold marker body bit
  refine h.trans ?_
  simp only [event,(unifLaw (Fin s)).const]
  simp [volume,uniform,flag,Fin.sum_univ_three]
  ring

omit [NeZero s] in
theorem site_mass (j : Fin s) : event (uniform (DataSpace s ℓ R Z))
    (fun x => body x ∧ site x = j) = siteMass s := by
  have h := lane (R := R) (Z := Z)
    (fun i (_ : Fin ℓ) (k : Fin s) => i ≠ 0 ∧ k = j)
  refine h.trans ?_
  simp only [(unifLaw (Fin ℓ)).const]
  simp [volume,event,uniform,flag,Fin.sum_univ_three,siteMass]
  ring

def predict (P : SplitLaw (uniform (DataSpace s ℓ R Z))) (g : P.Label → Fin s) (ι : ℝ) :
    SitePrediction (uniform (DataSpace s ℓ R Z)) (Fin s) :=
  ⟨P,body,site,g,ι⟩

omit [NeZero s] in
theorem equal_sites (P : SplitLaw (uniform (DataSpace s ℓ R Z))) (g : P.Label → Fin s)
    (ι : ℝ) : (predict P g ι).equalSites := fun j => site_mass j

end DataSpace

#print axioms DataSpace.body_mass
#print axioms DataSpace.marker_mass
#print axioms DataSpace.equal_sites
end
end RegularityTowerHeight
