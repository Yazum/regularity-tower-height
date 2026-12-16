import Papers.RegularityTowerHeight.DetectionBounds
import Papers.RegularityTowerHeight.RegionCost
import Papers.RegularityTowerHeight.Allow
import Papers.RegularityTowerHeight.PairedResponse

/- v2 §3.4. Assemble detection using the remaining interference bound (3.13). -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y T V H K : Type*} [Fintype X] [Fintype Y] [Fintype T] [Fintype V]
    {θ : ℝ} {μ : X → ℝ} {ν : Y → ℝ}
    {P : SitePrediction μ (Fin (siteCount θ))} {Q : SitePrediction ν (Fin (siteCount θ))}
    (A : Selection P) (B : Selection Q) (U : Fin (siteCount θ) → Fin (siteCount θ) → Prop)
    (L : X → T) (M : Y → V) {f : T → H} {g : V → K}
    {D : Tables T V H K} {a ε p q u : ℝ} (W Z : X × Y → ℝ) (R : SignFlips Q)

variable [Fintype H] [Fintype K]

theorem detect_from_noise (h : Small θ) (ha : 0 < a) (ht : a ≤ P.threshold)
    (he : 0 < ε) (hg : 20*ε ≤ 1/4)
    (hu : 0 ≤ u) (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (hw : θ^2 ≤ u^2*p*q) (hw' : u^2*p*q ≤ 1/100)
    (hsite : P.equalSites) (hbody : event ν Q.body = 2/3)
    (hl : SiteUniform P L) (hm : SiteUniform Q M)
    (hd : GoodTables f g D (u^2) p q (θ^80))
    (hs : SwingData P U M (fun z => D.signal f g (L z.1) (M z.2)) W Z R ε)
    (hx : LowerGroups A L f (10^4*a) p) (hy : LowerGroups B M g (10^4*a) q)
    (hx' : UpperGroups A L f u p) (hy' : UpperGroups B M g u q) (href : Reference A L f p)
    (hn : charged A B U L M D f g (fun _ _ x y => Z (x,y)^2) ≤
      activeMass A B U L M f g D / 10^6 + θ^30) :
    selectedMass A B U / 100 - θ^20 ≤
      regionCost P Q U (badClasses P Q W a ε) := by
  letI : NeZero (siteCount θ) := ⟨h.site_budget.pos.ne'⟩
  obtain ⟨hb,hb'⟩ := region_range (P := P) (Q := Q) U (badClasses P Q W a ε)
  have hcharge := charge_bad A B U L M D f g (badClasses P Q W a ε)
    (class_charge A B U L M hl hm hd hu hp hq hx' hy')
  have hupper := allow A B U L M W hl hm hd ha ht he.le (by positivity) hp hp' hq hq' hx hy
  refine detector_bound h hw (selectedMass_pos _ _ _) hb hb'
    (activation_mass A B U L M hl hm hd) hcharge hupper ?_
  have h₁ := integrate_responses A B U L M D f g W Z R hs (ha.trans_le ht) he hg
  have h₂ := (abs_le.mp (response_center A B U L M D f g W Z R hs hsite hbody)).1
  have h₃ := reference_signal A B U L M hl hm hd hp.le ((sq_nonneg θ).trans hw) hw' href
  linarith only [h₁,h₂,h₃,hn]
end V2

#print axioms V2.detect_from_noise
end
end RegularityTowerHeight
