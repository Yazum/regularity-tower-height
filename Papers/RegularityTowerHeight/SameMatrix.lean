import Papers.RegularityTowerHeight.StrictHeight
import Papers.RegularityTowerHeight.DiagonalRate
import Papers.RegularityTowerHeight.ClassicalOptimal

/- v2 §1.1. Use the very same Boolean adjacency matrix for the independent and common tests. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Shores

def MatrixSeparation : Prop :=
  ∀ K : ℝ, 0 < K → ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ e → ∀ N : ℕ, ∃ n ≥ N, ⌈δ⁻¹⌉₊ ≤ n ∧
    ∃ G : SimpleGraph (Fin n), ∃ P Q : Cells (Fin n),
      P.IsEquipartition ∧ Q.IsEquipartition ∧ P.parts.card = Q.parts.card ∧
      ⌈δ⁻¹⌉₊ ≤ P.parts.card ∧ P.parts.card ≤ n ∧ countOK (graphBits G) (equalParams δ) P Q ∧
      (lgStar P.parts.card:ℝ) ≤ 700000 * (1/δ^4) ∧
      ∀ T : Cells (Fin n), T.IsEquipartition → ⌈δ⁻¹⌉₊ ≤ T.parts.card →
        (#(Bad G δ T):ℝ) ≤ (#T.parts:ℝ)^2 * δ →
        1/10^58 * scale δ ≤ (lgStar T.parts.card:ℝ) ∧
        K * (lgStar P.parts.card:ℝ) < (lgStar T.parts.card:ℝ)

theorem separation_of (hu : UpperBound FiniteBound) : MatrixSeparation := by
  intro K hk
  obtain ⟨e,he,ht,hgap⟩ := height_gap K
  refine ⟨e,he,by linarith only [(small_one he ht).le],fun δ hd hs N => ?_⟩
  obtain ⟨n,hn,hmin,G,hG⟩ := common_counterexample (small_ten hd (hs.trans ht)) N
  have hp := diagonal_small hd (hs.trans ht)
  obtain ⟨M,hM,_,hsize⟩ := hu (equalParams δ) (hp.mono (by norm_num))
  rw [equal_rate] at hsize
  obtain ⟨P,Q,hP,hQ,heq,hl,hmax,hc⟩ := hM n hmin (graphBits G)
  have ht' := (Nat.cast_le (α := ℝ) |>.mpr
    (monotone_height (hmax.trans (min_le_left _ _)))).trans hsize
  refine ⟨n,hn,hmin,G,P,Q,hP,hQ,heq,hl,hmax.trans (min_le_right _ _),hc,ht',
    fun T hT hm hb => ?_⟩
  have hh := hG T hT hm hb
  exact ⟨hh,(mul_le_mul_of_nonneg_left ht' hk.le).trans_lt ((hgap δ hd hs).trans_le hh)⟩

theorem same_matrix : MatrixSeparation := separation_of finite_upper
end V2

#print axioms V2.separation_of
#print axioms V2.same_matrix
end
end RegularityTowerHeight
