import Papers.RegularityTowerHeight.ListDeletions

/- §3.3, lem:reset. Here r denotes the lower bound on active mass. Errors are unnormalized, with body mass 2/3. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical

namespace SitePrediction
variable {X Y Z V J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {μ : X → ℝ} {ν : Y → ℝ} (P : SitePrediction μ Z) (Q : SitePrediction ν V)
    (L : X → J) {n : ℕ} (K : Y → Fin n) {p ζ τ a ε b r : ℝ} {W : X × Y → ℝ}

def outlier (Q : SitePrediction ν V) (K : Y → Fin n) (τ : ℝ)
    (N : Z → Y → Prop) (z : Z) :=
  (1/50)*event ν (N z) < Q.missedAt K τ (N z)

theorem reset (N : Z → Y → Prop) (T : WordTable J n p ζ)
    (hrev : ∀ z, ReverseBlock ν W (fun x => P.body x ∧ P.site x = z) (N z) L K T ε)
    (hn : 0 < n) (ha : 0 < a) (he : 0 ≤ ε) (ht : 2*a ≤ (1/500)*τ)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hz : 0 ≤ ζ)
    (hs : 2*a ≤ p*(1/100000)) (hv : 800*(p*τ+ζ*p^2) ≤ (p*(1/100000))^2)
    (hi : 0 ≤ P.threshold) (hi' : P.threshold ≤ 1/100000)
    (hN : ∀ z, Q.SiteUnion (N z)) (hc : ∀ z y, N z y → Q.body y)
    (hr : 0 < r) (harea : ∀ z, r ≤ event ν (N z))
    (hb : b ≤ ((1/100)*r)*(1/150000))
    (hbad : P.part.cost Q.part W a a ε ≤ b)
    (hinit : P.siteError ≤ 1/150000)
    (hmix : event μ (fun x => P.body x ∧ Q.outlier K τ N (P.site x)) ≤ 1/150000) :
    P.error L τ ≤ 1/7500 := by
  let H := fun i => (1/100)*r < Q.fails (P.part.post i) W a ε
  have hh : event P.part.weight H ≤ 1/150000 :=
    P.heavy_rows Q hbad (by positivity) hb
  have hlight (i : P.part.Label) (ho : ¬ Q.outlier K τ N (P.guess i)) (h : ¬ H i) :
      event (P.part.post i) (P.unlisted L τ i) < 1/100000 := by
    exact ReverseBlock.light P Q i (hrev (P.guess i)) hn ha he ht
      (hN _) (hc _) (le_of_not_gt ho)
      ((le_of_not_gt h).trans (mul_le_mul_of_nonneg_left (harea _) (by norm_num)))
      hp hp' hz (by norm_num) hs hv
  have hx := P.error_after_deletions L (Q.outlier K τ N) H (by norm_num) hi hlight
  linarith only [hx,hinit,hi',hh,hmix]

end SitePrediction

#print axioms SitePrediction.reset
end
end RegularityTowerHeight
