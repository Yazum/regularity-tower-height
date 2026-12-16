import Papers.RegularityTowerHeight.Specification
import Papers.RegularityTowerHeight.Rounding

/- L6. Ordinary good pairs lift to all fractional subrectangles.
Work with edge mass until the final division. -/
namespace RegularityTowerHeight
open Finset
noncomputable section

variable {α β : Type*}

def rect (s : Finset α) (t : Finset β) (D : α → β → ℝ) (w : α → ℝ) (v : β → ℝ) :=
  ∑ i ∈ s, w i * ∑ j ∈ t, v j * D i j

theorem rect_shift (s : Finset α) (t : Finset β) (D : α → β → ℝ)
    (w : α → ℝ) (v : β → ℝ) (p q : ℝ) :
    rect s t (fun i j => p * D i j - q) w v =
      p * rect s t D w v - q * ((∑ i ∈ s, w i) * ∑ j ∈ t, v j) := by
  unfold rect
  simp_rw [show ∀ i j, v j * (p * D i j - q) = p * (v j * D i j) - v j * q
    from fun i j => by ring, sum_sub_distrib, ← mul_sum, ← sum_mul]
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, ← mul_assoc]
  rw [mul_comm q, mul_assoc, mul_comm (∑ j ∈ t, v j) q]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring
  ring

/-- Test both signs of the discrepancy. No independent sampling of the
values of the test functions is needed. -/
theorem fractional_numerator (s : Finset α) (t : Finset β)
    (D : α → β → ℝ) (w : α → ℝ) (v : β → ℝ) {k l d ε : ℝ}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (hv : ∀ j ∈ t, 0 ≤ v j ∧ v j ≤ 1)
    (hm : k + 1 ≤ ∑ i ∈ s, w i) (hn : l + 1 ≤ ∑ j ∈ t, v j)
    (test : ∀ a ⊆ s, ∀ b ⊆ t, k ≤ (a.card : ℝ) → l ≤ (b.card : ℝ) →
      |(∑ i ∈ a, ∑ j ∈ b, D i j) - d * (a.card * (b.card : ℝ))| ≤
        ε * (a.card * (b.card : ℝ))) :
    |rect s t D w v - d * ((∑ i ∈ s, w i) * ∑ j ∈ t, v j)| ≤
      ε * ((∑ i ∈ s, w i) * ∑ j ∈ t, v j) := by
  have bound (p : ℝ) (hp : p = 1 ∨ p = -1) :
      p * rect s t D w v - (p*d+ε) * ((∑ i ∈ s, w i) * ∑ j ∈ t, v j) ≤ 0 := by
    rw [← rect_shift]
    refine round_rectangle s t _ w v hs ht hw hv hm hn ?_
    intro a ha b hb ka lb
    have h := abs_le.mp (test a ha b hb ka lb)
    simp_rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    rcases hp with rfl | rfl <;> linarith only [h.1, h.2]
  exact abs_le.mpr ⟨by linarith only [bound (-1) (.inr rfl)],
    by linarith only [bound 1 (.inl rfl)]⟩

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def adjEntry (i j : Fin n) : ℝ := if G.Adj i j then 1 else 0

theorem edge_sum (a b : Finset (Fin n)) :
    ∑ i ∈ a, ∑ j ∈ b, adjEntry G i j = (#(G.interedges a b) : ℝ) := by
  rw [G.interedges_def, natCast_card_filter, sum_product]
  rfl

theorem edge_error {ε : ℝ} {s t : Finset (Fin n)}
    (h : Good G ε s t) (a : Finset (Fin n)) (ha : a ⊆ s)
    (b : Finset (Fin n)) (hb : b ⊆ t) (ka : (#s : ℝ)*ε ≤ #a)
    (lb : (#t : ℝ)*ε ≤ #b) (hka : 0 < (#s : ℝ)*ε) (hlb : 0 < (#t : ℝ)*ε) :
    |(∑ i ∈ a, ∑ j ∈ b, adjEntry G i j) -
      (G.edgeDensity s t : ℝ) * (#a * (#b : ℝ))| ≤ ε * (#a * (#b : ℝ)) := by
  have hd := h ha hb ka lb
  have hm := mul_pos (hka.trans_le ka) (hlb.trans_le lb)
  rw [G.edgeDensity_def a b, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_natCast, Rat.cast_natCast, div_sub' hm.ne', abs_div,
      abs_of_pos hm, div_le_iff₀ hm] at hd
  rw [edge_sum]
  simpa only [mul_comm (G.edgeDensity s t : ℝ)] using hd

/-- A pair of blocks in L6. We use a one-vertex margin on each side.
The manuscript's block-size bound gives a margin of at least two. -/
theorem good_fractional {ε : ℝ} {s t : Finset (Fin n)}
    (h : Good G ε s t) (hs : s.Nonempty) (ht : t.Nonempty)
    (hsz : 1 ≤ (#s : ℝ)*ε) (htz : 1 ≤ (#t : ℝ)*ε)
    (w v : Fin n → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1)
    (hv : ∀ j ∈ t, 0 ≤ v j ∧ v j ≤ 1)
    (hm : (#s : ℝ)*(2*ε) ≤ ∑ i ∈ s, w i) (hn : (#t : ℝ)*(2*ε) ≤ ∑ j ∈ t, v j) :
    |rect s t (adjEntry G) w v / ((∑ i ∈ s, w i) * ∑ j ∈ t, v j) -
       (G.edgeDensity s t : ℝ)| ≤ ε := by
  have hm' : (#s : ℝ)*ε + 1 ≤ ∑ i ∈ s, w i := by linarith
  have hn' : (#t : ℝ)*ε + 1 ≤ ∑ j ∈ t, v j := by linarith
  have hp : 0 < ((∑ i ∈ s, w i) * ∑ j ∈ t, v j) := mul_pos (by linarith) (by linarith)
  have hnum := fractional_numerator s t (adjEntry G) w v hs ht hw hv hm' hn'
    (fun a ha b hb ka lb => edge_error G h a ha b hb ka lb (by linarith) (by linarith))
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  simpa only [mul_comm (G.edgeDensity s t : ℝ)] using hnum

#print axioms fractional_numerator
#print axioms good_fractional
end
end RegularityTowerHeight
