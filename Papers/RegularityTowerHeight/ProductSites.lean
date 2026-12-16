import Papers.RegularityTowerHeight.DataSpace
import Papers.RegularityTowerHeight.SiteMarginals

/- v2 §§3–4. Condition on a site and independently refresh either two or four distinct labels. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Function
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {s ℓ : ℕ} {R : Type*}
    [Fintype R] [Nonempty R] [NeZero ℓ]

abbrev GridSpace (s ℓ : ℕ) (R : Type*) {I : Type*} (A : I → Type*) :=
  DataSpace s ℓ R (∀ i, A i)

variable (P : SplitLaw (uniform (GridSpace s ℓ R A))) (g : P.Label → Fin s) (ι : ℝ)

theorem site_one (i : I) :
    SiteUniform (DataSpace.predict P g ι) (fun x => x.2 i) := by
  intro z f
  let G : GridSpace s ℓ R A → ℝ := fun x => flag (DataSpace.body x ∧ DataSpace.site x = z)
  have h : volume (uniform (GridSpace s ℓ R A)) G = siteMass s := DataSpace.site_mass z
  exact (independent_at i G f (fun _ _ => rfl)).trans (by rw [h])

theorem site_two (i j : I) (hij : i ≠ j) :
    SiteUniform (DataSpace.predict P g ι) (fun x => (x.2 i,x.2 j)) := by
  intro z f
  rw [uniform_prod f]
  have h := site_one P g ι i z (fun a => volume (uniform (A j)) (fun b => f (a,b)))
  rw [← h,refresh j]
  simp only [replaceAt,DataSpace.predict,SitePrediction.atSite,DataSpace.body,DataSpace.site,
    update_self,update_of_ne hij,vol_smul]

theorem site_four (i j k l : I) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    SiteUniform (DataSpace.predict P g ι)
      (fun x => ((x.2 i,x.2 j),(x.2 k,x.2 l))) := by
  intro z f
  rw [uniform_prod f]
  have h := site_two P g ι i j hij z (fun a =>
    volume (uniform (A k × A l)) (fun b => f (a,b)))
  rw [← h,refresh l]
  simp only [replaceAt,DataSpace.predict,SitePrediction.atSite,DataSpace.body,DataSpace.site,
    update_self,update_of_ne hil,update_of_ne hjl,update_of_ne hkl,vol_smul]
  rw [refresh k]
  simp only [replaceAt,update_self,update_of_ne hik,update_of_ne hjk,vol_smul,
    uniform_prod (X := A k) (Y := A l)]
end V2

#print axioms V2.site_one
#print axioms V2.site_two
#print axioms V2.site_four
end
end RegularityTowerHeight
