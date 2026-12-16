import Papers.RegularityTowerHeight.Region
import Papers.RegularityTowerHeight.CrossSignal
import Papers.RegularityTowerHeight.ExpandNoise
import Papers.RegularityTowerHeight.NoiseBudget

/- v2 (3.13). The full regional interference bound for an arbitrary level and arbitrary selectors. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y : Type*} [Fintype X] [Fintype Y] {θ : ℝ}
    {μ : X → ℝ} {ν : Y → ℝ} {P : SitePrediction μ (Fin (siteCount θ))} {Q : SitePrediction ν (Fin (siteCount θ))}


variable {I : Type*} [Fintype I] [DecidableEq I] {u p q ε : ℝ}
  {E : I → Pattern X Y} {U : Fin (siteCount θ) → Fin (siteCount θ) → Prop} {W : X × Y → ℝ}
  {σ : I → Fin (siteCount θ) → Y → ℝ} {R : I → SignFlips Q}

namespace Region
variable (h : Region P Q E U W σ R θ u p q ε) (A : Selection P) (B : Selection Q)
include h

theorem noise (i : I) (ht : Small θ) (hp : P.equalSites) (hm : event ν Q.body = 2/3)
    (hg : (20*ε)^2 ≤ 1) (hw : 0 ≤ u^2*p*q) :
    charged A B U (E i).L (E i).M (E i).D (E i).f (E i).g
        (fun _ _ x y => interference P E σ ε i (x,y) ^ 2) ≤
      activeMass A B U (E i).L (E i).M (E i).f (E i).g (E i).D / 10^6 + θ^30 := by
  letI : NeZero (siteCount θ) := ⟨ht.site_budget.pos.ne'⟩
  let J := (univ : Finset I).erase i
  let F := fun j => (E j).term P (σ j)
  have hn : (J.card:ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ J
  have hc := (mul_le_mul_of_nonneg_right hn (pow_nonneg ht.pos.le 5)).trans h.count
  have hv := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn
    (sq_nonneg (20*ε))) hw).trans h.variance
  have ha := active_nonneg A B U (E i).L (E i).M (E i).D (E i).f (E i).g
  unfold interference
  rw [expand_noise A B U (E i).L (E i).M (E i).D (E i).f (E i).g J F (20*ε)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    (noise_budget ht ha hg (Nat.cast_nonneg _) hc hv)
  refine split_squares J _ (by positivity) ?_ ?_
  · intro j hj
    have hne : i ≠ j := (mem_erase.mp hj).1.symm
    obtain ⟨hx,hy⟩ := h.pair i j hne
    simp only [F,(E j).term_sq (σ j) (h.signs j)]
    exact charge_signal A B U (E i).L (E i).M (E i).D (E i).f (E i).g (E j).L (E j).M
      hx hy (h.tables j)
  intro j _ k _ hjk
  exact cross_signal A B U (E i).L (E i).M (E i).D (E i).f (E i).g hp hm (R j)
    (F j) (F k) ((E j).term_abs _ (h.signs j)) ((E k).term_abs _ (h.signs k))
    (fun t y => h.fixed j t y i) (h.own_term j) (h.other_term j k hjk)

end Region
end V2

#print axioms V2.Region.noise
end
end RegularityTowerHeight
