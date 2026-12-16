import Papers.RegularityTowerHeight.Reports
import Papers.RegularityTowerHeight.TowerCost
import Papers.RegularityTowerHeight.Permutation

/- U4, quantitative stopping. N is the number of disjoint windows and h
pays for the initial polynomial parameters. The mixture is common to both ends. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
universe u

theorem u4_arithmetic {δ Δ x Z : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1/64)
    (hx : 0 < x) (hx' : 1 ≤ δ * x^2) (h0 : 0 ≤ Δ) (h : Δ ≤ δ^4/8388608)
    (hz : δ^6 * Z ≤ 16 * δ^3 * δ^5 + 512 * δ^3 * Δ + 524288 * δ^2 * (2 / x)^2 * Δ) :
    Z ≤ δ := by
  have hb : (2 / x)^2 ≤ 4*δ := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    linarith
  have hd : 16 * δ^3 * δ^5 ≤ δ^7/4 :=
    by linarith only [mul_le_mul_of_nonneg_right hsmall (pow_nonneg hδ.le 7)]
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 524288 * δ^2)) h0
  have hf := mul_le_mul_of_nonneg_left h (pow_nonneg hδ.le 3)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < δ^6)
  linarith only [hz,he,hf,hd,pow_nonneg hδ.le 7]

def Mixed {X : Type u} [Fintype X] (W : X × X → ℝ) (δ : ℝ) (k : ℕ) : Prop :=
  ∃ (J : Type u) (_inst : Fintype J) (q : J → ℝ) (K : J → X → ℝ),
    Fintype.card J ≤ k ∧ Mixture q K ∧ expense W δ δ (δ/2) q q K K ≤ δ

theorem U4 {X : Type u} [Fintype X] [Nonempty X] {W : X × X → ℝ}
    (hw : Bounded W) (hs : ∀ z, W z.swap = W z)
    {L r h N : ℕ} {δ : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1/64)
    (hr : 0 < r) (hL : 2*2^r ≤ L) (hbal : 1 ≤ δ * ((L:ℝ)*r)^2)
    (hN : 0 < N) (hN' : 1/(N:ℝ) ≤ δ^4/8388608)
    (hbase : 5 ≤ tower h) (hL' : L ≤ tower h)
    (hbin : bins (δ^5) ≤ tower h) (hstep : steps (δ^5) ≤ tower h) :
    Mixed W δ (tower (h + 3*(N*L) + 3)) := by
  classical
  have hξ : 0 < δ^5 := by positivity
  obtain ⟨C,hc,hg,hh⟩ := build_chain (W := W) hw hξ
  have hw' (z) : |W z| ≤ 1 := by rw [abs_of_nonneg (hw z).1];exact (hw z).2
  obtain ⟨j,hj,hΔ⟩ := light_window W C hw' L N hN
  let P := fun i => C (j*L+i)
  have hp (i : ℕ) : Ready W (δ^5) (P i) (P (i+1)) := hh (j*L+i)
  obtain ⟨b,w,hb,_,_,ha⟩ := permuted_slots hr hL
  have hpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  obtain ⟨q,K,hq,he⟩ := report_bound hp hw hξ.le hs ha hb hδ (by positivity)
  refine ⟨Reports (PermL L) P L,inferInstance,q,K,?_,hq,?_⟩
  · rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_perm,Fintype.card_fin]
    have hj' : j*L+(L-1) ≤ N*L := by
      have := Nat.mul_le_mul_right L hj
      rw [Nat.succ_mul] at this
      omega
    have hh' := tower_mono (Nat.le_add_right h (3*(N*L)))
    apply report_count _ (hL'.trans hh') (hbase.trans hh')
    exact (chain_size C hc hg hbin hstep hbase (j*L+(L-1))).trans
      (tower_mono (by omega))
  · exact u4_arithmetic hδ hsmall (by positivity) hbal
      (deltaE_nonneg (Ready.nested hp) W L) (hΔ.trans hN') he

#print axioms u4_arithmetic
#print axioms U4
end
end RegularityTowerHeight
