import Papers.RegularityTowerHeight.CommonLift
import Papers.RegularityTowerHeight.DirectEdges
import Papers.RegularityTowerHeight.TypeObstruction

/- v2 §5.2. Arbitrarily large graph countermodels at multiples of the mass denominator. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Shores
variable {A : Type*} [Fintype A] {μ : A → ℝ} {V : A × A → ℝ} {δ : ℝ} {M k : ℕ}

def Excludes {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (δ : ℝ) (M : ℕ) :=
  ∀ P : Finpartition (univ : Finset (Fin n)), P.IsEquipartition → ⌈δ⁻¹⌉₊ ≤ #P.parts →
    (#(Bad G δ P):ℝ) ≤ (#P.parts:ℝ)^2 * δ → M < #P.parts

theorem common_failure (h : ForcesCommon μ V (10*δ) M)
    (hw : Bounded V) (hs : ∀ z, V z.swap = V z)
    (hc : Counts μ k) (hk : 0 < k) (hm : 0 < M) (he : 0 < δ) (he' : 2*δ ≤ 1)
    (N : ℕ) : ∃ n ≥ N, k ∣ n ∧ 4*(M:ℝ)/δ ≤ n ∧ ⌈δ⁻¹⌉₊ ≤ n ∧
      ∃ G : SimpleGraph (Fin n), Excludes G δ M := by
  obtain ⟨n,hn,hd,hn₀,hmn,hsize,hbig,hdiag⟩ := draw_order he (by linarith) hm hk
    (max N ⌈δ⁻¹⌉₊)
  obtain ⟨X,hX⟩ := replicas hc hd
  have hξ : 0 < graphCut δ M := by unfold graphCut;positivity
  obtain ⟨G,hG⟩ := symmetric_draw (fun i j => V (X i,X j))
    (fun i j => (hs (X i,X j)).symm) (fun i j => hw _) hξ
    (by exact_mod_cast (show 1 ≤ n from hn₀)) hbig hdiag
  refine ⟨n,(le_max_left _ _).trans hn,hd,hmn,(le_max_right _ _).trans hn,G,?_⟩
  intro P hP hmin hb
  by_contra! hM
  exact (h.obstruction hw (by positivity) n hn₀ X hX P
    (common_lift he he' hP hmin hM hb hsize hG)).not_ge hM

theorem common_lower (h : ForcesCommon μ V (10*δ) M)
    (hw : Bounded V) (hs : ∀ z, V z.swap = V z)
    (hc : Counts μ k) (hk : 0 < k) (hm : 0 < M) (he : 0 < δ) (he' : 2*δ ≤ 1) :
    M < R δ he := by
  obtain ⟨n,_,_,_,hn,G,hG⟩ := common_failure h hw hs hc hk hm he he' 0
  obtain ⟨P,hP,hmin,hM,_,hb⟩ := R_valid he n hn G
  exact (hG P hP hmin hb).trans_le hM
end V2

#print axioms V2.common_failure
#print axioms V2.common_lower
end
end RegularityTowerHeight
