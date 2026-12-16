import Papers.RegularityTowerHeight.Deviation
import Papers.RegularityTowerHeight.CoveredCost

/- §3.3. Bound the exceptional columns before sign reversal, allowing the partition to read the signs. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace SitePrediction
variable {X Y Z J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {μ : X → ℝ} {ν : Y → ℝ}
    (Q : SitePrediction ν Z) (L : Y → J) {τ a ε : ℝ}
    {N : Y → Prop} {W : X × Y → ℝ}

def missedAt (τ : ℝ) (N : Y → Prop) :=
  volume Q.part.weight fun i => event (Q.part.post i) (fun y => N y ∧ Q.missed L τ i y)

def fails (Q : SitePrediction ν Z) (μ : X → ℝ) (W : X × Y → ℝ) (a ε : ℝ) :=
  volume Q.part.weight fun i => loss W a a ε μ (Q.part.post i)

theorem active_cost (hN : Q.SiteUnion N) (hb : ∀ y, N y → Q.body y)
    (E : J → Y → Prop)
    (ht : ∀ i, Room W a a ε μ (Q.part.post i) →
      ∀ k, event (Q.part.post i) (E k) ≤ (1/500)*τ) :
    event ν (fun y => N y ∧ E (L y) y) ≤
      Q.missedAt L τ N + Q.fails μ W a ε + (1/500)*event ν N := by
  rw [← Q.part.event_avg,← Q.part.event_avg N,← vol_smul]
  unfold missedAt fails
  rw [← vol_add,← vol_add]
  refine Q.part.prior.mono fun i => ?_
  have hi := Q.part.conditional i
  unfold loss
  split
  next hr =>
    rw [add_zero]
    refine (hi.event_union ?_).trans (add_le_add le_rfl
      (Q.covered_cost L i hN E (by norm_num : (0:ℝ) ≤ 1/500) (ht i hr)))
    intro y hy
    by_cases h : Q.covered L τ i y
    · exact Or.inr ⟨hy.1,h,hy.2⟩
    exact Or.inl ⟨hy.1,hb _ hy.1,h⟩
  next =>
    refine (hi.event_bounds _).2.trans ?_
    exact (le_add_of_nonneg_left (hi.event_bounds _).1).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hi.event_bounds N).1))

def tail (μ : X → ℝ) (W : X × Y → ℝ) (R : J → Bool → X → Prop)
    (ε : ℝ) (k : J) (y : Y) :=
  4*ε < |rowMean μ W (R k true) y - rowMean μ W (R k false) y|

theorem active_deviation (hN : Q.SiteUnion N) (hb : ∀ y, N y → Q.body y)
    (hμ : Law μ) (ha : 0 < a) (he : 0 ≤ ε) (ht : 2*a ≤ (1/500)*τ)
    (R : J → Bool → X → Prop) (good : J → Prop)
    (hR : ∀ k, good k → ∀ b, a ≤ event μ (R k b))
    (hm : Q.missedAt L τ N ≤ (1/50)*event ν N)
    (hf : Q.fails μ W a ε ≤ (1/100)*event ν N) :
    event ν (fun y => N y ∧ good (L y) ∧ tail μ W R ε (L y) y) ≤
      (4/125)*event ν N := by
  let E := fun k y => good k ∧ tail μ W R ε k y
  have hu (i : Q.part.Label) (hr : Room W a a ε μ (Q.part.post i)) (k : J) :
      event (Q.part.post i) (E k) ≤ (1/500)*τ := by
    by_cases hk : good k
    · exact ((Q.part.conditional i).event_mono (fun _ h => h.2)).trans
        ((hr.deviation hμ (Q.part.conditional i) ha he (hR k hk true) (hR k hk false)).trans ht)
    have hz : event (Q.part.post i) (E k) = 0 := by simp [event,E,hk,volume,flag]
    rw [hz]
    exact (show 0 ≤ 2*a by positivity).trans ht
  refine (Q.active_cost L hN hb E hu).trans ?_
  linarith only [hm,hf]

end SitePrediction

#print axioms SitePrediction.active_cost
#print axioms SitePrediction.active_deviation
end
end RegularityTowerHeight
