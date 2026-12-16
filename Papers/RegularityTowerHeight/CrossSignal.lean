import Papers.RegularityTowerHeight.ChargeSignal

/- v2 (3.13). Orthogonality in the row site for two different interfering levels. -/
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
theorem cross_signal [NeZero s] (f : T → H) (g : V → K)
    (hp : P.equalSites) (hm : event ν Q.body = 2/3) (R : SignFlips Q)
    (F G : X → Y → ℝ)
    (hf : ∀ x y, |F x y| ≤ 1) (hg : ∀ x y, |G x y| ≤ 1)
    (hc : ∀ t y, M (R.flip t y) = M y)
    (hf' : ∀ t x y, F x (R.flip t y) = siteSign t (P.site x) * F x y)
    (hg' : ∀ t x y, G x (R.flip t y) = G x y) :
    |charged A B U L M D f g (fun _ _ x y => F x y * G x y)| ≤ 1/Real.sqrt s := by
  apply signed_study A B U R (fun _ x y => D.signal f g (L x) (M y)*(F x y*G x y)) hp hm
  intro i x y hx _hu
  constructor
  · obtain ⟨h₁,h₂⟩ := signal_range D f g (L x) (M y)
    rw [abs_mul,abs_of_nonneg h₁,abs_mul]
    exact mul_le_one₀ h₂ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_le_one₀ (hf x y) (abs_nonneg _) (hg x y))
  intro t
  simp only [hc,hf',hg',(A.atom_support hx).2.2]
  ring
end V2

#print axioms V2.cross_signal
end
end RegularityTowerHeight
