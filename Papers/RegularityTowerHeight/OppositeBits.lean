import Papers.RegularityTowerHeight.Mode
import Papers.RegularityTowerHeight.Deviation
import Papers.RegularityTowerHeight.SiteRecovery

/- v2 §3.1. Two admissible opposite bits force a bad neighbour on the same set of markers. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y J : Type*} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
  {W : X × Y → ℝ} {a ε : ℝ} {ℓ : ℕ}
  {T : WordTable J ℓ (1/2) (1/2)} {E : X → Prop} {d : X → J} {G : Fin ℓ → Y → Prop}

theorem mean_fixed {F : X → Prop} {r : ℝ} (hm : Law μ) (hf : 0 < event μ F)
    (f : X → ℝ) (h : ∀ x, F x → f x = r) :
    volume (givenEvent μ F) f = r := by
  refine Eq.trans ?_ ((given_law hm hf).const r)
  exact sum_congr rfl fun x _ => by
    by_cases hx : givenEvent μ F x = 0
    · simp [hx]
    rw [h x (given_support hx)]

theorem opposite_bits (hm : Law μ) (hn : Law ν)
    (hw : Encodes W E G d T) (ha : 0 < a) (he : ε < 1/2)
    (k : Fin ℓ) (h0 : a ≤ event μ (bitAt T E d k false))
    (h1 : a ≤ event μ (bitAt T E d k true)) (hg : a ≤ event ν (G k)) :
    ¬Room W a a ε μ ν := by
  intro h
  obtain ⟨c,_,hr⟩ := h.event_means hm hn ha
  have hu (b : Bool) (hb : a ≤ event μ (bitAt T E d k b)) :
      |(if b then (1:ℝ) else 0) - c| ≤ ε := by
    have hd := hr _ _ hb hg
    have hh : volume (givenEvent ν (G k)) (rowMean μ W (bitAt T E d k b)) =
        if b then 1 else 0 := by
      refine mean_fixed hn (ha.trans_le hg) _ ?_
      intro y hy
      exact mean_fixed hm (ha.trans_le hb) _ fun x hx => (hw _ x y hx.1 hy).trans hx.2
    rwa [hh] at hd
  have hl := abs_le.mp (hu false h0)
  have ht := abs_le.mp (hu true h1)
  simp only [Bool.false_eq_true,if_false,if_true] at hl ht
  linarith

theorem minority_charge (hm : Law μ) (Q : SplitLaw ν) (hw : Encodes W E G d T)
    (ha : 0 < a) (he : ε < 1/2) (hl : 0 < ℓ) (hs : 6*(ℓ:ℝ)*a ≤ 1)
    (k : Fin ℓ) (hg : event ν (G k) = 1/(3*ℓ)) :
    min (event μ (bitAt T E d k false)) (event μ (bitAt T E d k true)) ≤
      a + 6*ℓ*volume Q.weight (fun j => loss W a a ε μ (Q.post j)*event (Q.post j) (G k)) := by
  have hp : (0:ℝ) < ℓ := by exact_mod_cast hl
  have hn (j) : 0 ≤ loss W a a ε μ (Q.post j)*event (Q.post j) (G k) := by
    unfold loss
    split
    · simp
    rw [one_mul]
    exact ((Q.conditional j).event_bounds _).1
  rcases le_total a (min (event μ (bitAt T E d k false)) (event μ (bitAt T E d k true)))
    with ht|ht
  · obtain ⟨h0,h1⟩ := le_min_iff.mp ht
    have ht' (j) : event (Q.post j) (G k) ≤
        a + loss W a a ε μ (Q.post j)*event (Q.post j) (G k) := by
      by_cases hj : a ≤ event (Q.post j) (G k)
      · rw [loss,if_neg (opposite_bits hm (Q.conditional j) hw ha he k h0 h1 hj),one_mul]
        exact le_add_of_nonneg_left ha.le
      exact (le_of_not_ge hj).trans (le_add_of_nonneg_right (hn j))
    have hb := Q.prior.mono ht'
    rw [Q.event_avg,hg,vol_add,Q.prior.const] at hb
    have hh := (div_le_iff₀ (by positivity : (0:ℝ) < 3*ℓ)).mp hb
    refine (min_le_left _ _).trans (((hm.event_bounds _).2).trans ?_)
    linarith only [hh,hs,ha]
  · exact ht.trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (sum_nonneg fun j _ => mul_nonneg (Q.prior.pos _) (hn j))))
end V2

#print axioms V2.opposite_bits
#print axioms V2.minority_charge
end
end RegularityTowerHeight
