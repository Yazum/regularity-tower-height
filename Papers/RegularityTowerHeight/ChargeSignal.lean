import Papers.RegularityTowerHeight.ActiveProbe
import Papers.RegularityTowerHeight.FixCurrent

/- v2 (3.13). One other level contributes at most w M + ν, even for selectors that read both levels. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y T V H K : Type*} [Fintype X] [Fintype Y]
    {s : ℕ} {μ : X → ℝ} {ν : Y → ℝ}
    {P : SitePrediction μ (Fin s)} {Q : SitePrediction ν (Fin s)}
    (A : Selection P) (B : Selection Q) (U : Fin s → Fin s → Prop)
    (L : X → T) (M : Y → V) {f : T → H} {g : V → K}
    (D : Tables T V H K)
variable (f : T → H) (g : V → K)
    {T' V' H' K' : Type*} [Fintype T] [Fintype V] [Nonempty T] [Nonempty V]
    [Fintype T'] [Fintype V'] (N : X → T') (O : Y → V') {f' : T' → H'} {g' : V' → K'}
    {D' : Tables T' V' H' K'} {d p q r : ℝ}

omit [Fintype T] [Fintype V] [Nonempty T] [Nonempty V] in
theorem signal_range (x : T) (y : V) :
    0 ≤ D.signal f g x y ∧ D.signal f g x y ≤ 1 := by
  rcases signal_bit D f g x y with h|h <;> rw [h] <;> norm_num

theorem charge_signal [NeZero s]
    (hl : SiteUniform P (fun x => (L x,N x))) (hm : SiteUniform Q (fun y => (M y,O y)))
    (hd : GoodTables f' g' D' d p q r) :
    charged A B U L M D f g (fun _ _ x y => D'.signal f' g' (N x) (O y)) ≤
      d*p*q * activeMass A B U L M f g D + r := by
  let C := fun z : (Fin s × T) × (Fin s × V) =>
    flag (U z.1.1 z.2.1) * D.signal f g z.1.2 z.2.2
  have hc : Bounded C := Bounded.prod (fun _ => flag_bounds _) (fun z => signal_range D f g _ _)
  let F := fun z : (P.part.Label × X) × (Q.part.Label × Y) =>
    D'.signal f' g' (N z.1.2) (O z.2.2) - d*p*q
  have hk : ∀ i j, |volume (tensor (over A.selected (siteType P L) i)
      (over B.selected (siteType Q M) j)) F| ≤ r := by
    intro i j
    have h := hd allFirst _ _ (fix_coupling A L N hl i) (fix_coupling B M O hm j)
    rw [volume_image₂] at h
    simp only [allFirst,Tables.product,target,readPair,readMean,sampled,pairMean,twinType,
      endpoint,pick,if_true,Bool.false_eq_true,if_false,mul_one,old,row,col] at h
    exact h
  have h := (abs_le.mp (localize C hc hk)).2
  have he : volume (tensor A.selected B.selected)
      (fun z => C (siteType P L z.1,siteType Q M z.2)*F z) =
      charged A B U L M D f g (fun _ _ x y => D'.signal f' g' (N x) (O y)) -
      d*p*q * activeMass A B U L M f g D := by
    rw [charged,activeMass,study,study,← vol_smul,← vol_sub]
    exact congrArg _ (funext fun z => by simp only [C,F,siteType];ring)
  rw [he] at h
  exact sub_le_iff_le_add'.mp h
end V2

#print axioms V2.signal_range
#print axioms V2.charge_signal
end
end RegularityTowerHeight
