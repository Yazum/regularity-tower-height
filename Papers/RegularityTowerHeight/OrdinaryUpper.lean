import Papers.RegularityTowerHeight.Fractional
import Papers.RegularityTowerHeight.IntegerConversion
import Papers.RegularityTowerHeight.RoundingCost

/- U5. The finite input graph, with the exact off-diagonal convention.
No divisibility assumption is needed even for the small-order case. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {δ ε : ℝ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def adjacency (z : Fin n × Fin n) := adjEntry G z.1 z.2

theorem adjacency_bounds : Bounded (adjacency G) := by
  intro z
  unfold adjacency adjEntry
  split <;> norm_num

theorem adjacency_swap (z : Fin n × Fin n) : adjacency G z.swap = adjacency G z := by
  simp only [adjacency,adjEntry,Prod.fst_swap,Prod.snd_swap,G.adj_comm z.2 z.1]

theorem edge_mean (A B : Finset (Fin n)) :
    blockMean (adjacency G) A B = (G.edgeDensity A B:ℝ) := by
  change (∑ x ∈ A, ∑ y ∈ B, adjEntry G x y) / _ = _
  rw [edge_sum,G.edgeDensity_def,Rat.cast_div,Rat.cast_mul,
    Rat.cast_natCast,Rat.cast_natCast,Rat.cast_natCast]

theorem bad_in_faults (P : Cells (Fin n)) (hδ : 0 < δ) (h : 4*δ ≤ ε) :
    Bad G ε P ⊆ faults (adjacency G) (4*δ) (4*δ) (4*(δ/2)) P P := by
  intro z hz
  obtain ⟨ha,hb,_⟩ := mem_offDiag.mp (mem_filter.mp hz).1
  refine mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,fun hok => (mem_filter.mp hz).2 ?_⟩
  intro S hs T ht hs' ht'
  have h1 := hok.weaken h h (by linarith : 4*(δ/2) ≤ ε)
  rw [mul_comm] at hs' ht'
  simpa only [edge_mean] using h1 S hs T ht hs' ht'

def Witnesses (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) (M : ℕ) :=
  ∃ P : Cells (Fin n), P.IsEquipartition ∧ ⌈ε⁻¹⌉₊ ≤ P.parts.card ∧
    P.parts.card ≤ M ∧ P.parts.card ≤ n ∧
    ((Bad G ε P).card:ℝ) ≤ (P.parts.card:ℝ)^2 * ε

theorem small_graph {M : ℕ} (he : 0 < ε) (hn : ⌈ε⁻¹⌉₊ ≤ n) (hs : n ≤ M) :
    Witnesses G ε M := by
  refine ⟨⊥, Finpartition.bot_isEquipartition _, ?_⟩
  have hb := card_le_card (bad_subset G ε ⊥)
  rw [Finpartition.nonUniforms_bot G he,card_empty] at hb
  rw [Finpartition.card_bot,card_univ,Fintype.card_fin,Nat.eq_zero_of_le_zero hb,Nat.cast_zero]
  exact ⟨hn,hs,le_rfl,by positivity⟩

theorem large_graph {h : ℕ} (hδ : 0 < δ) (h1 : 4*δ ≤ 1) (he : 4*δ ≤ ε)
    (hh : 5 ≤ tower h) (ht : 1000 ≤ δ^3 * tower h)
    (hn : tower (h+11) ≤ n) (hmix : Mixed (adjacency G) δ (tower h)) :
    Witnesses G ε (tower (h+11)) := by
  let m := tower (h+2)
  have hn' : tower (h+11) ≤ Fintype.card (Fin n) := by simpa using hn
  haveI : Nonempty (Fin n) := Fintype.card_pos_iff.mp ((tower_lower _).trans_le hn' |>
    lt_of_le_of_lt (Nat.zero_le _))
  have hm : 0 < m := (Nat.zero_le _).trans_lt (tower_lower _)
  have hk := colour_budget hδ (by linarith) hh ht
  have hm' : m ≤ tower (h+11) := tower_mono (by omega)
  obtain ⟨H,ζ,hw,hτ,hζ⟩ := rounding_parameters (adjacency_bounds G) hδ hh ht hn'
  obtain ⟨P,hP,hsize,hb⟩ := U5 hmix (adjacency_bounds G) hδ h1 hm (hm'.trans hn') hk
    H hw hτ hζ
  refine ⟨P,hP,?_⟩
  rw [hsize]
  refine ⟨Nat.ceil_le.mpr ?_,hm',hm'.trans hn,?_⟩
  · rw [← one_div,div_le_iff₀ (by linarith : 0 < ε),mul_comm]
    have h5 : (5:ℝ) ≤ tower h := by exact_mod_cast hh
    exact (show (1:ℝ) ≤ tower h by linarith).trans
      (hk.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
  · exact (Nat.cast_le.mpr (card_le_card (bad_in_faults G P hδ he))).trans
      (hb.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)))

theorem valid_of_mixed {h : ℕ} (hδ : 0 < δ) (h1 : 4*δ ≤ 1) (he : 4*δ ≤ ε)
    (hh : 5 ≤ tower h) (ht : 1000 ≤ δ^3 * tower h)
    (hmix : ∀ n, 0 < n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Mixed (adjacency G) δ (tower h)) :
    Valid ε (tower (h+11)) := by
  intro n hn G inst
  rcases le_total n (tower (h+11)) with hs | hs
  · exact small_graph G (by linarith) hn hs
  · exact large_graph G hδ h1 he hh ht hs
      (hmix n ((Nat.zero_le _).trans_lt ((tower_lower _).trans_le hs)) G)

#print axioms bad_in_faults
#print axioms small_graph
#print axioms large_graph
#print axioms valid_of_mixed
end
end RegularityTowerHeight
