import Papers.RegularityTowerHeight.AtRowSite
import Papers.RegularityTowerHeight.SignFlips

/- v2 §3.4. Center the row response in a single sign before selecting columns. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y T V H K : Type*} [Fintype X] [Fintype Y]
    {s : ℕ} {μ : X → ℝ} {ν : Y → ℝ}
    {P : SitePrediction μ (Fin s)} {Q : SitePrediction ν (Fin s)}
    (A : Selection P) (B : Selection Q) (U : Fin s → Fin s → Prop)

    (R : SignFlips Q) (F : P.part.Label → X → Y → ℝ)

def siteSign (t z : Fin s) : ℝ := if t = z then -1 else 1

def BySite (P : SitePrediction μ (Fin s)) (U : Fin s → Fin s → Prop)
    (R : SignFlips Q) (F : P.part.Label → X → Y → ℝ) (A : Selection P) : Prop :=
  ∀ i x y, A.atom i x ≠ 0 → U (P.guess i) (Q.site y) →
    |F i x y| ≤ 1 ∧ ∀ t, F i x (R.flip t y) = siteSign t (P.guess i) * F i x y

theorem site_alternates (h : BySite P U R F A) :
    R.Alternates (atRowSite A U F Q) := by
  have he (t z y) :
      atRowSite A U F Q z (R.flip t y) = siteSign t z * atRowSite A U F Q z y := by
    rw [atRowSite,atRowSite,← vol_smul]
    refine sum_congr rfl ?_
    rintro ⟨i,x⟩ _
    by_cases hx : A.atom i x = 0
    · simp [Selection.selected,hx]
    by_cases hz : P.guess i = z
    · subst z
      by_cases hu : U (P.guess i) (Q.site y)
      · simp only [R.site,(h i x y hx hu).2 t]
        ring
      simp [R.site,flag,hu]
    simp [flag,hz]
  constructor
  · intro i y
    simp [he,siteSign]
  intro i j hij y
  simp [he,siteSign,Ne.symm hij]

theorem signed_study [NeZero s] (hp : P.equalSites) (hm : event ν Q.body = 2/3)
    (h : BySite P U R F A) :
    |study A B U (fun i _ => F i)| ≤ 1/Real.sqrt s := by
  rw [study_sites]
  exact R.selected_sum _ B (site_alternates A U R F h) hm
    (atRowSite_bound A U F Q hp (fun i x y hu hx => (h i x y hx hu).1))

def centered (P : SitePrediction μ (Fin s)) (R : SignFlips Q)
    (F : P.part.Label → X → Y → ℝ) (i : P.part.Label) (x : X) (y : Y) :=
  (F i x y - F i x (R.flip (P.guess i) y))/2

theorem center_by_site
    (hb : ∀ i x y, |F i x y| ≤ 1)
    (hi : ∀ i x y, A.atom i x ≠ 0 → U (P.guess i) (Q.site y) →
      ∀ t, t ≠ P.guess i → F i x (R.flip t y) = F i x y) :
    BySite P U R (centered P R F) A := by
  intro i x y hx hu
  constructor
  · rw [centered,abs_le]
    constructor <;> linarith only [abs_le.mp (hb i x y),abs_le.mp (hb i x (R.flip (P.guess i) y))]
  intro t
  by_cases ht : t = P.guess i
  · subst t
    simp only [centered,siteSign,if_true,R.twice]
    ring
  rw [centered,centered,siteSign,if_neg ht,one_mul,hi i x y hx hu t ht,
    R.commute,hi i x (R.flip (P.guess i) y) hx (by rwa [R.site]) t ht]
end V2

#print axioms V2.site_alternates
#print axioms V2.signed_study
#print axioms V2.center_by_site
end
end RegularityTowerHeight
