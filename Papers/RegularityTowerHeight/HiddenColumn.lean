import Papers.RegularityTowerHeight.ColumnTower
import Papers.RegularityTowerHeight.ColumnLoss
import Papers.RegularityTowerHeight.Upper

/- v2 §2.4. A single bound for every finite uniform symmetric kernel. All ordered pairs count. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
universe u

theorem loss_account {δ Δ x Z : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1/64)
    (hx : 0 < x) (hx' : 1 ≤ 64*δ*x^2) (h0 : 0 ≤ Δ) (h : Δ ≤ δ^4/8388608)
    (hz : δ^6 * Z ≤ 8*δ^3*δ^6 + 1024*δ^3*(δ^6+Δ) +
      64*(512*δ^2/x^2*Δ)) : Z ≤ δ := by
  have hb : 512*δ^2/x^2 ≤ 32768*δ^3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hx' (sq_nonneg δ)]
  have he := mul_le_mul_of_nonneg_right hb h0
  have hf := mul_le_mul_of_nonneg_left h (pow_nonneg hδ.le 3)
  have hg := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hsmall 2) (pow_nonneg hδ.le 7)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < δ^6)
  linarith only [hz,he,hf,hg,pow_nonneg hδ.le 7]

theorem hidden_levels {X : Type u} [Fintype X] [Nonempty X] {W : X × X → ℝ}
    (hw : Bounded W) (hs : ∀ z, W z.swap = W z)
    {L h N : ℕ} {δ : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1/64)
    (hL : 0 < L) (hbal : 1 ≤ 64 * δ * ((L:ℝ)*scales L)^2)
    (hN : 0 < N) (hN' : 1/(N:ℝ) ≤ δ^4/8388608)
    (hbase : 5 ≤ tower h) (hL' : L ≤ tower h)
    (hstep : ⌊1/(δ^6)^2⌋₊ ≤ tower h) :
    Mixed W δ (tower (h + 3*(N*L) + 3)) := by
  letI : NeZero L := ⟨hL.ne'⟩
  obtain ⟨C,hc,hg,hh⟩ := vertical_chain hw (by positivity : 0 < δ^6)
  have hw' (z) : |W z| ≤ 1 := by rw [abs_of_nonneg (hw z).1];exact (hw z).2
  obtain ⟨j,hj,hΔ⟩ := light_block C hw' L N hN
  let P := fun i => C (j*L+i)
  have hp : ChainClean P W (δ^6) := ⟨fun i => hh.nested (j*L+i),fun i => hh.cut (j*L+i)⟩
  obtain ⟨q,K,hq,he⟩ := report_bound hp hw hs hδ L
  refine ⟨Reports (Draws L) P L,inferInstance,q,K,?_,hq,?_⟩
  · rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    have hj' : j*L+(L-1) ≤ N*L := by
      have := Nat.mul_le_mul_right L hj
      rw [Nat.succ_mul] at this
      omega
    have hh' := tower_mono (Nat.le_add_right h (3*(N*L)))
    refine (report_count ?_ (hL'.trans hh') (hbase.trans hh')).trans (tower_mono (by omega))
    exact (chain_size C hc hg hstep hbase (j*L+(L-1))).trans (tower_mono (by omega))
  · have hr : 0 ≤ rise P W L := by
      rw [← jump_energy hp]
      exact sum_nonneg fun _ _ => squareAvg_nonneg _
    have ht : 0 < scales L := Nat.succ_pos _
    exact loss_account hδ hsmall (by positivity) hbal hr (hΔ.trans hN') he

theorem common_upper {δ : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1/64) (hl : 72 ≤ Real.log (1/δ)) :
    ∃ j : ℕ, (∀ {X : Type u} [Fintype X] [Nonempty X] {W : X × X → ℝ},
      Bounded W → (∀ z, W z.swap = W z) → Mixed W δ (tower j)) ∧ 5 ≤ tower j ∧ 1000 ≤ δ^3 * tower j ∧
      ((j+11:ℕ):ℝ) * δ^4 * Real.sqrt δ * Real.log (1/δ) ≤ upperConstant := by
  obtain ⟨hL,hbal,hwin⟩ := block_length hδ hl
  let L := blockLength δ
  have hwin' : (L:ℝ) * Real.sqrt δ * Real.log (1/δ) ≤ 24 := hwin.trans (by norm_num)
  obtain ⟨N,hn,hN,hNu,hN'⟩ := choose_windows hδ (by linarith)
  obtain ⟨h5,hL',ht,_,_⟩ := base_bounds hδ (by linarith) hN (by linarith) hwin'
  have hh := tower_mono (show N ≤ N+4+3*(N*L)+3 by omega)
  have hh' := tower_mono (show N ≤ N+4 by omega)
  exact ⟨N+4+3*(N*L)+3,fun {_} _ _ {_} hw hs => hidden_levels hw hs hδ hsmall hL hbal hn hN'
    (h5.trans hh') (hL'.trans hh') (stage_count hδ ht h5),h5.trans hh,
    ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by positivity)),
    height_account hδ (by linarith) hn hL hNu hwin'⟩
end V2

#print axioms V2.loss_account
#print axioms V2.hidden_levels
#print axioms V2.common_upper
end
end RegularityTowerHeight
