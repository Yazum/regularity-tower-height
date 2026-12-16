import Papers.RegularityTowerHeight.CommonHeight
import Papers.RegularityTowerHeight.ReadyLayout
import Papers.RegularityTowerHeight.CommonFailure
import Papers.RegularityTowerHeight.ResetScale

/- v2 §§4 and 5.2. A symmetric adjacency matrix obstructing every admissible common partition. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {θ : ℝ} {D : Scales (10^4*θ)} {L V m : ℕ}

theorem Dimensions.graph {δ : ℝ} {E : Scales (10^4*(10*δ))} (h : Dimensions E L V m)
    (N : ℕ) : ∃ n ≥ N, ⌈δ⁻¹⌉₊ ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      Excludes G δ (cutoff (widths (10*δ) (V*(L+1)))) := by
  let θ := 10*δ
  haveI : NeZero (siteCount θ) := ⟨h.small.small.site_budget.pos.ne'⟩
  haveI : ∀ i, NeZero (widths θ i) := fun i => ⟨(h.small.small.width_pos i).ne'⟩
  haveI : NeZero m := ⟨h.pos.2.2.ne'⟩
  obtain ⟨F,hF⟩ := h.layout
  obtain ⟨ℓ,hℓ,hw,⟨T⟩⟩ := h.small.tiny.words
  haveI : NeZero ℓ := ⟨hℓ.ne'⟩
  have hh : 8*(10*δ+6*(10*δ)) ≤ 1/100000 := by linarith only [h.small.le]
  have hf := F.forces T hF hw hh
  obtain ⟨n,hn,_,_,hs,G,hG⟩ := common_failure hf (F.kernel_bounded T) (F.kernel_symm T)
    (uniform_counts (F.Point ℓ)) Fintype.card_pos h.cutoff_pos
    (by linarith only [h.small.pos]) (by linarith only [h.small.le]) N
  exact ⟨n,hn,hs,G,hG⟩

theorem common_counterexample {δ : ℝ} (hs : CommonSmall (10*δ)) (N : ℕ) :
    ∃ n ≥ N, ⌈δ⁻¹⌉₊ ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      ∀ P : Finpartition (univ : Finset (Fin n)), P.IsEquipartition → ⌈δ⁻¹⌉₊ ≤ #P.parts →
      (#(Bad G δ P):ℝ) ≤ (#P.parts:ℝ)^2 * δ →
      1/10^58 * scale δ ≤ (lgStar P.parts.card:ℝ) := by
  obtain ⟨E,A,B,C,h⟩ := hs.dimensions
  obtain ⟨n,hn,hmin,G,hG⟩ := h.graph N
  refine ⟨n,hn,hmin,G,fun P hp hm hb => ?_⟩
  have hd : 0 < δ := by linarith only [hs.pos]
  linarith only [h.height_lower (hG P hp hm hb),scale_ten hd hs]
end V2

#print axioms V2.Dimensions.graph
#print axioms V2.common_counterexample
end
end RegularityTowerHeight
