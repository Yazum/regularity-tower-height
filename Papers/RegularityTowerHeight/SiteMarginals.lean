import Papers.RegularityTowerHeight.Redraw
import Papers.RegularityTowerHeight.Localization
import Papers.RegularityTowerHeight.CopyProjection
import Papers.RegularityTowerHeight.SiteData

/- v2 §3.4. Both projected marginals are dominated after conditioning on a site. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X T : Type*} [Fintype X] [Fintype T] {s : ℕ} {μ : X → ℝ}
    {P : SitePrediction μ (Fin s)} {A : Selection P}

def SiteUniform (P : SitePrediction μ (Fin s)) (L : X → T) :=
  ∀ z (f : T → ℝ), volume μ (fun x => flag (P.atSite z x) * f (L x)) =
    siteMass s * volume (uniform T) f

def copySite (P : SitePrediction μ (Fin s)) (u : P.part.Label × X × X) := P.guess u.1

def copyType (L : X → T) (u : P.part.Label × X × X) := bothMap L u.2

theorem slice_cost (P : SitePrediction μ (Fin s)) (z : Fin s) (i : P.part.Label)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    flag (P.guess i = z) * volume (P.part.post i) (fun x => flag (P.slice i x)*f x) ≤
      volume (P.part.post i) (fun x => flag (P.atSite z x)*f x) := by
  rw [← vol_smul]
  refine (P.part.conditional i).mono fun x => ?_
  rw [← mul_assoc,← flag_and]
  exact mul_le_mul_of_nonneg_right (flag_le fun h => ⟨h.2.1,h.2.2.trans h.1⟩) (hf x)

namespace Redraw
variable (R : Redraw A)

theorem at_site (z : Fin s) (b : Bool) (F : X → ℝ) (hf : ∀ x, 0 ≤ F x) :
    volume (over R.joint (copySite P) z) (fun u => F (pick b u.2)) ≤
      (s:ℝ)*(3/2) * volume μ (fun x => flag (P.atSite z x)*F x) := by
  rw [← P.part.average,← vol_smul,volume,volume,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  have hh := (mul_le_mul_of_nonneg_left (R.marginal_test i b F hf)
    (flag_bounds (P.guess i = z)).1).trans (slice_cost P z i F hf)
  have ht := mul_le_mul_of_nonneg_left hh
    (mul_nonneg (P.part.prior.pos i) (by positivity : (0:ℝ) ≤ s*(3/2:ℝ)))
  rw [← mul_assoc (P.part.weight i) ((s:ℝ)*(3/2))]
  refine le_trans (le_of_eq ?_) ht
  simp only [over,joint,copySite,Selection.weight,Fintype.card_fin,Fintype.sum_prod_type,mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem at_types {L : X → T} (h : SiteUniform P L) (z : Fin s) :
    Subcoupling (imageMass (over R.joint (copySite P) z) (copyType (P := P) L)) := by
  rw [probe_iff]
  constructor
  · intro i
    unfold imageMass
    refine sum_nonneg fun u _ => ?_
    split
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (R.joint_pos _)) (flag_bounds _).1
    exact le_rfl
  intro b g hg
  rw [vol_image]
  have he (u) : pick b (copyType (P := P) L u) = L (pick b u.2) := by cases b <;> rfl
  simp_rw [he]
  refine (R.at_site z b (fun x => g (L x)) (fun _ => hg _)).trans_eq ?_
  rw [h z g,← mul_assoc]
  have hs := site_mass_total (Fin.pos z)
  rw [show (s:ℝ)*(3/2)*siteMass s = 1 by linarith only [hs],one_mul]

end Redraw
end V2

#print axioms V2.slice_cost
#print axioms V2.Redraw.at_site
#print axioms V2.Redraw.at_types
end
end RegularityTowerHeight
