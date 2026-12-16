import Papers.RegularityTowerHeight.SelectorMarginal

/- v2 (3.13). Fix a site and current type. The other type still gives a dominated diagonal coupling. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X T J : Type*} [Fintype X] [Fintype T] [Fintype J] {s : ℕ}
    {μ : X → ℝ} {P : SitePrediction μ (Fin s)} (A : Selection P)
    (L : X → T) (N : X → J)

def siteType (P : SitePrediction μ (Fin s)) (L : X → T) (z : P.part.Label × X) :=
  (P.guess z.1,L z.2)

def twinType (N : X → J) (z : P.part.Label × X) := (N z.2,N z.2)

theorem fix_site_type (hl : SiteUniform P (fun x => (L x,N x))) (z : Fin s × T)
    (F : J → ℝ) (hf : ∀ t, 0 ≤ F t) :
    volume (over A.selected (siteType P L) z) (fun x => F (N x.2)) ≤ volume (uniform J) F := by
  let G := fun x => flag (L x = z.2)*F (N x)
  have he : volume (over A.selected (siteType P L) z) (fun x => F (N x.2)) =
      (Fintype.card (Fin s × T):ℝ) *
        volume A.marginal (fun x => flag (P.site x = z.1)*G x) := by
    rw [← A.guessed]
    rcases z with ⟨z,t⟩
    simp only [volume,over,siteType,G,Prod.mk.injEq,flag_and,mul_sum,mul_assoc]
  have ht : volume (bodyLaw P) (fun x => flag (P.site x = z.1)*G x) =
      3/2*(siteMass s * volume (uniform (T × J))
        (fun p => flag (p.1 = z.2)*F p.2)) := by
    rw [← hl z.1 (fun p => flag (p.1 = z.2)*F p.2)]
    simp only [bodyLaw,SitePrediction.atSite,flag_and,volume,mul_sum,G,mul_assoc]
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left
    (show _ ≤ volume (bodyLaw P) (fun x => flag (P.site x = z.1)*G x) from
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (A.marginal_range x).2
        (mul_nonneg (flag_bounds _).1 (mul_nonneg (flag_bounds _).1 (hf _)))) (Nat.cast_nonneg _)) ?_
  rw [ht,uniform_prod]
  have ht' : (Fintype.card T:ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨z.2⟩).ne'
  have hs : (s:ℝ) ≠ 0 := by exact_mod_cast (Fin.pos z.1).ne'
  simp only [vol_smul]
  simp [volume,flag,uniform,Fintype.card_prod,siteMass]
  exact le_of_eq (by field_simp)

theorem fix_coupling (hl : SiteUniform P (fun x => (L x,N x))) (z : Fin s × T) :
    Subcoupling (imageMass (over A.selected (siteType P L) z) (twinType (P := P) N)) := by
  rw [probe_iff]
  constructor
  · intro u
    unfold imageMass
    refine sum_nonneg fun x _ => ?_
    split
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (A.selected_pos _)) (flag_bounds _).1
    exact le_rfl
  intro b F hf
  rw [vol_image]
  cases b <;> exact fix_site_type A L N hl z F hf
end V2

#print axioms V2.fix_site_type
#print axioms V2.fix_coupling
end
end RegularityTowerHeight
