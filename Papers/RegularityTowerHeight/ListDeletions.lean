import Papers.RegularityTowerHeight.ReverseTest

/- §3.3. Weight of classes with too many bad partners, and cost of deleting exceptional sites. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical

namespace SitePrediction
variable {X Y Z V J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {μ : X → ℝ} {ν : Y → ℝ} (P : SitePrediction μ Z) (Q : SitePrediction ν V)
    (L : X → J) {τ a ε b d r : ℝ} {W : X × Y → ℝ}

theorem heavy_rows (h : P.part.cost Q.part W a a ε ≤ b) (hr : 0 < r)
    {m : ℝ} (hb : b ≤ r*m) :
    event P.part.weight (fun i => r < Q.fails (P.part.post i) W a ε) ≤ m := by
  let f := fun i => Q.fails (P.part.post i) W a ε
  have hf (i) : 0 ≤ f i := by
    refine sum_nonneg fun j _ => mul_nonneg (Q.part.prior.pos _) ?_
    dsimp only [loss]
    split <;> norm_num
  have he := event_mean P.part.prior hf r (fun _ => True)
  simp only [true_and,show flag True = 1 by simp [flag],one_mul] at he
  exact le_of_mul_le_mul_left (he.trans (h.trans hb)) hr

theorem site_charge (S : Z → Prop) (B : P.part.Label → Prop)
    (hd : 0 ≤ d)
    (h : ∀ i, ¬ S (P.guess i) → ¬ B i →
      event (P.part.post i) (P.unlisted L τ i) < d) (i : P.part.Label) :
    event (P.part.post i) (P.unlisted L τ i) ≤
      d + event (P.part.post i) (fun x => P.body x ∧ S (P.site x)) + flag (B i) := by
  have hm := P.part.conditional i
  have hu := (hm.event_bounds (fun x => P.body x ∧ S (P.site x))).1
  by_cases hs : S (P.guess i)
  · have ht : event (P.part.post i) (P.unlisted L τ i) ≤
        event (P.part.post i) (fun x => P.body x ∧ S (P.site x)) := by
      refine hm.event_mono fun x hx => ⟨hx.1.2.1,?_⟩
      rw [hx.1.2.2]
      exact hs
    linarith only [ht,hd,(flag_bounds (B i)).1]
  by_cases hb : B i
  · rw [flag,if_pos hb]
    exact ((hm.event_bounds _).2).trans (le_add_of_nonneg_left (add_nonneg hd hu))
  linarith only [h i hs hb,hu,(flag_bounds (B i)).1]

theorem error_after_deletions (S : Z → Prop) (B : P.part.Label → Prop)
    (hd : 0 ≤ d) (hi : 0 ≤ P.threshold)
    (h : ∀ i, ¬ S (P.guess i) → ¬ B i →
      event (P.part.post i) (P.unlisted L τ i) < d) :
    P.error L τ ≤ P.siteError + P.threshold + (d +
      event μ (fun x => P.body x ∧ S (P.site x)) + event P.part.weight B) := by
  refine (P.split_error L hi).trans (add_le_add le_rfl ?_)
  have he := P.part.prior.mono (P.site_charge L S B hd h)
  rw [vol_add,vol_add,P.part.prior.const,P.part.event_avg] at he
  exact he

end SitePrediction

#print axioms SitePrediction.heavy_rows
#print axioms SitePrediction.error_after_deletions
end
end RegularityTowerHeight
