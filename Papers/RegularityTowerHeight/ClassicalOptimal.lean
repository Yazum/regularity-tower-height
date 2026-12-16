import Papers.RegularityTowerHeight.CommonGraph
import Papers.RegularityTowerHeight.CommonThreshold
import Papers.RegularityTowerHeight.Upper

/- Theorem 1.1. The v2 lower bound with the earlier verified upper bound. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {δ : ℝ}

theorem monotone_height {n k : ℕ} (h : n ≤ k) : lgStar n ≤ lgStar k :=
  (lgStar_le_iff _ _).mpr (h.trans ((lgStar_le_iff k _).mp le_rfl))

theorem classical_lower (hd : 0 < δ) (hs : δ ≤ commonThreshold) :
    1/10^58 * scale δ ≤ (lgStar (R δ hd):ℝ) := by
  obtain ⟨n,_,hn,G,hG⟩ := common_counterexample (small_ten hd hs) 0
  obtain ⟨P,hP,hm,hk,_,hb⟩ := R_valid hd n hn G
  exact (hG P hP hm hb).trans (Nat.cast_le.mpr (monotone_height hk))

theorem combine_classical (h :
    ∃ C e : ℝ, 0 < C ∧ 0 < e ∧ e < 1/2 ∧
      ∀ ε : ℝ, ∀ he : 0 < ε, ε ≤ e → (lgStar (R ε he) : ℝ) ≤ C * scale ε) :
    ExactStatement := by
  obtain ⟨C,e,hC,he,he',hu⟩ := h
  exact ⟨1/10^58,C,min commonThreshold e,by norm_num,hC,lt_min commonThreshold_pos he,
    (min_le_right _ _).trans_lt he',fun ε hε hs =>
      ⟨classical_lower hε (le_min_iff.mp hs).1,hu ε hε (le_min_iff.mp hs).2⟩⟩

theorem classical_optimal : ExactStatement := combine_classical classical_upper

theorem classical_candidate : Candidate := candidate_iff_exact.mpr classical_optimal
end V2

#print axioms V2.classical_lower
#print axioms V2.classical_optimal
#print axioms V2.classical_candidate
end
end RegularityTowerHeight
