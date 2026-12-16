import Papers.RegularityTowerHeight.OrderCeiling
import Papers.RegularityTowerHeight.OrdinaryUpper

/- v2 §5.1. One and the same equitable partition on both sides, including the small-order regime. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {n k : ℕ} {δ : ℝ} {W : Fin n × Fin n → ℝ}

theorem rounded_common (h : Mixed W δ k) (hw : Bounded W)
    (hk : 0 < k) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (hn : largeOrder (quotaCount k δ) n δ) :
    ∃ P : Cells (Fin n), P.IsEquipartition ∧ P.parts.card = quotaCount k δ ∧
      ⌈δ⁻¹⌉₊ ≤ P.parts.card ∧
      ((faults W δ δ (2*δ) P P).card:ℝ) ≤ (2*δ)*P.parts.card*P.parts.card := by
  obtain ⟨J,fj,p,K,hj,hp,he⟩ := h
  obtain ⟨hm,h₁,h₂⟩ := quota_bounds hk hδ le_rfl
  obtain ⟨R⟩ := rounding hw hm hδ h1 hn
  obtain ⟨P⟩ := R.make hδ hp
  have hb : weightBad W δ δ δ p p K K ≤ δ :=
    (hp.law.mono (fun i => hp.law.mono (fun j =>
      irregular_le_loss (W := W) (ε := δ) (hp.kernel i) (hp.kernel j) h1 h1))).trans he
  exact ⟨P.cells,P.equi,P.count,h₂.trans_eq P.count.symm,by
    rw [P.count]; exact R.count hδ le_rfl le_rfl le_rfl le_rfl h₁ hp hp hj hj hb P P⟩

theorem common_bad (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : Cells (Fin n)) (hδ : 0 < δ) :
    Bad G (2*δ) P ⊆ faults (adjacency G) δ δ (2*δ) P P := by
  intro z hz
  obtain ⟨ha,hb,_⟩ := mem_offDiag.mp (mem_filter.mp hz).1
  refine mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,fun hok => (mem_filter.mp hz).2 ?_⟩
  intro S hs T ht hs' ht'
  have h1 := hok.weaken (by linarith : δ ≤ 2*δ) (by linarith : δ ≤ 2*δ) le_rfl
  rw [mul_comm] at hs' ht'
  simpa only [edge_mean] using h1 S hs T ht hs' ht'

theorem valid_two {h : ℕ} (hδ : 0 < δ) (h1 : δ ≤ 1) (hh : 5 ≤ tower h)
    (ht : 1000 ≤ δ^3 * tower h)
    (hmix : ∀ n, 0 < n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Mixed (adjacency G) δ (tower h)) :
    Valid (2*δ) (tower (h+11)) := by
  intro N hn G inst
  rcases le_total N (tower (h+11)) with hs | hs
  · exact small_graph G (by positivity) hn hs
  have hN := (Nat.zero_le _).trans_lt ((tower_lower _).trans_le hs)
  obtain ⟨P,hP,hc,hm,hb⟩ := rounded_common (hmix N hN G) (adjacency_bounds G)
    (by omega) hδ h1 (order_ceiling hδ h1 hh ht hs)
  have hmin := Nat.ceil_mono (inv_anti₀ hδ (by linarith : δ ≤ 2*δ))
  have hmax := hc.le.trans ((quota_ceiling hδ h1 hh ht).trans
    (tower_mono (show h+2 ≤ h+11 by omega)))
  refine ⟨P,hP,hmin.trans hm,hmax,hmax.trans hs,?_⟩
  exact (Nat.cast_le.mpr (card_le_card (common_bad G P hδ))).trans
    (hb.trans_eq (by ring))
end V2

#print axioms V2.rounded_common
#print axioms V2.common_bad
#print axioms V2.valid_two
end
end RegularityTowerHeight
