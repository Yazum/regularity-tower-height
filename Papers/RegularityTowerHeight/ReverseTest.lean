import Papers.RegularityTowerHeight.ReverseBlock
import Papers.RegularityTowerHeight.NoiseEvent
import Papers.RegularityTowerHeight.Reversal
import Papers.RegularityTowerHeight.LightRows

/- §3.3, lem:reset. A large amount of unlisted mass gives incompatible bounds before and after sign reversal. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
open SitePrediction
variable {X Y J V : Type*} [Fintype X] [Fintype Y]
    {μ : X → ℝ} {ν : Y → ℝ} {n : ℕ} {p ζ ε a τ : ℝ} {W : X × Y → ℝ}
    {U : X → Prop} {N : Y → Prop} {L : X → J} {K : Y → Fin n}
    {T : WordTable J n p ζ}

theorem ReverseBlock.contradiction (B : ReverseBlock ν W U N L K T ε)
    (hn : 0 < n) (hm : Law μ) (ha : 0 < a) (he : 0 ≤ ε)
    (ht : 2*a ≤ (1/500)*τ) (Q : SitePrediction ν V)
    (hN : Q.SiteUnion N) (hb : ∀ y, N y → Q.body y)
    (hprev : Q.missedAt K τ N ≤ (1/50)*event ν N)
    (hbad : Q.fails μ W a ε ≤ (1/100)*event ν N)
    (F : Finset (Fin n)) (hf : 200*(F.card:ℝ) ≤ n)
    (R : Fin n → Bool → X → Prop)
    (hr : ∀ k ∉ F, ∀ b, a ≤ event μ (R k b))
    (hs : ∀ k b x, R k b x → U x ∧ (k ∈ T.row (L x) ↔ b = true)) : False := by
  let good := fun k => k ∉ F
  let D := fun y => good (K y) ∧ tail μ W R ε (K y) y
  have hd := Q.active_deviation K hN hb hm ha he ht R good hr hprev hbad
  have hz := noise_failure_labels B.noise hm Q.part.base K (fun k => R k true) good
    (fun k hk => ha.trans_le (hr k hk true)) (A := N)
    (fun k x hx => B.rare k x (hs k true x hx).1)
  apply no_escape Q.part.base B.area B.preserves _ _ D (B.exceptions hn F hf) hz hd
  intro y hy
  by_cases hk : K y ∈ F
  · exact Or.inl ⟨hy,hk⟩
  by_cases hc : 1/2 < noiseMass μ (R (K y) true) B.noise y
  · exact Or.inr (Or.inl ⟨hy,hk,hc⟩)
  have h1 := B.signal y hy
  have hl := reversal_detect (W := W) (R := R) (y := y) (y' := B.rev y) (k := K y)
    hm he (fun b => ha.trans_le (hr _ hk b)) B.noise (le_of_not_gt hc) h1.1 h1.2
    (fun x hx => B.on_bit (hs _ _ x hx).1 hy ((hs _ _ x hx).2.mpr rfl))
    (fun x hx => B.off_bit (hs _ _ x hx).1 hy (fun h => Bool.false_ne_true ((hs _ _ x hx).2.mp h)))
  refine Or.inr (Or.inr (hl.imp (fun h => ⟨hk,h⟩) ?_))
  intro h
  unfold D
  rw [B.label y hy]
  exact ⟨hk,h⟩

variable [Fintype J] {Z : Type*}

theorem ReverseBlock.light (P : SitePrediction μ Z) (Q : SitePrediction ν V)
    (i : P.part.Label) (B : ReverseBlock ν W (P.slice i) N L K T ε)
    (hn : 0 < n) (ha : 0 < a) (he : 0 ≤ ε) (ht : 2*a ≤ (1/500)*τ)
    (hN : Q.SiteUnion N) (hb : ∀ y, N y → Q.body y)
    (hprev : Q.missedAt K τ N ≤ (1/50)*event ν N)
    (hbad : Q.fails (P.part.post i) W a ε ≤ (1/100)*event ν N)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hz : 0 ≤ ζ)
    {d : ℝ} (hd : 0 < d) (hs : 2*a ≤ p*d) (h : 800*(p*τ+ζ*p^2) ≤ (p*d)^2) :
    event (P.part.post i) (P.unlisted L τ i) < d := by
  by_contra! hbig
  obtain ⟨F,hf,hr⟩ := P.test_rows L i T (by linarith : 0 ≤ τ) hp hp' hz hd hs h hbig
  exact B.contradiction hn (P.part.conditional i) ha he ht Q hN hb hprev hbad F hf
    (P.rows L i T τ) hr (fun _ _ _ hx => ⟨hx.1.1.2,hx.2⟩)

#print axioms ReverseBlock.contradiction
#print axioms ReverseBlock.light
end
end RegularityTowerHeight
