import Papers.RegularityTowerHeight.ShortLists

/- §3.1, eq:end. Every class can cover only a limited share of each uniform label. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X Z J : Type*} [Fintype X] [Fintype J] {μ : X → ℝ}

theorem SplitLaw.one_event (P : SplitLaw μ) (i : P.Label) (E : X → Prop) :
    P.weight i * event (P.post i) E ≤ event μ E := by
  rw [← P.event_avg]
  exact single_le_sum (f := fun j => P.weight j * event (P.post j) E)
    (fun j _ => mul_nonneg (P.prior.pos _) ((P.conditional j).event_bounds _).1) (mem_univ i)

namespace SitePrediction
variable (P : SitePrediction μ Z) (L : X → J) {τ : ℝ}

omit [Fintype J] in
theorem load_le (i : P.part.Label) (j : J) :
    P.part.weight i * P.load L i j ≤ event μ (fun x => P.body x ∧ L x = j) := by
  exact (P.part.one_event i _).trans (P.part.base.event_mono
    fun _ h => ⟨h.1.2.1,h.2⟩)

theorem capacity (ht : 0 ≤ τ) {q : ℝ} (hq : 0 ≤ q)
    (hl : ∀ j, event μ (fun x => P.body x ∧ L x = j) ≤ q)
    (i : P.part.Label) :
    τ * (P.part.weight i * event (P.part.post i) (P.covered L τ i)) ≤ q := by
  rw [← P.listed,mul_sum]
  have hc := sum_le_sum (s := P.shortlist L τ i) (fun j _ => (P.load_le L i j).trans (hl j))
  rw [sum_const,nsmul_eq_mul] at hc
  exact (mul_le_mul_of_nonneg_left hc ht).trans (by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hq (P.list_size L τ i))

theorem final_size (ht : 0 ≤ τ) {b e : ℝ} (hb : 0 < b)
    (hm : event μ P.body = b)
    (hl : ∀ j, event μ (fun x => P.body x ∧ L x = j) ≤ b/Fintype.card J)
    (he : P.error L τ ≤ e*b) :
    (1-e)*τ*Fintype.card J ≤ P.part.count := by
  have hh := sum_le_sum (s := univ) (fun i _ => P.capacity L ht (by positivity) hl i)
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hh
  change τ * volume P.part.weight (fun i => event (P.part.post i) (P.covered L τ i)) ≤
    (P.part.count:ℝ)*(b/Fintype.card J) at hh
  have hg : τ*((1-e)*b) ≤ (P.part.count:ℝ)*(b/Fintype.card J) :=
    (mul_le_mul_of_nonneg_left (by linarith only [P.error_eq L τ,he,hm]) ht).trans hh
  by_cases hz : Fintype.card J = 0
  · rw [hz,Nat.cast_zero,mul_zero];exact Nat.cast_nonneg _
  have hj : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  rw [← mul_div_assoc,le_div_iff₀ hj] at hg
  apply le_of_mul_le_mul_right _ hb
  linarith only [hg]

end SitePrediction

#print axioms SitePrediction.capacity
#print axioms SitePrediction.final_size
end
end RegularityTowerHeight
