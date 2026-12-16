import Papers.RegularityTowerHeight.CommonThreshold
import Papers.RegularityTowerHeight.FiniteOptimal

/- v2 (1.1). Equal parameters for independent equitable graphs and weighted kernels. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Shores
variable {δ : ℝ}

theorem diagonal_small (hd : 0 < δ) (hs : δ ≤ commonThreshold) :
    (equalParams δ).small (1/10^24) := by
  have hh := small_one hd hs
  simp only [Params.small,Params.lo,Params.hi,equalParams,min_self,max_self]
  exact ⟨hd,by linarith only [hh.le],by linarith only [hh.mixed]⟩

def Diagonal (U : Params → ℕ → Prop) :=
  ∃ c C e : ℝ, 0 < c ∧ 0 < C ∧ 0 < e ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ e → ∃ M, U (equalParams δ) M ∧
      (∀ k, U (equalParams δ) k → M ≤ k) ∧
      c * (1 / δ^4) ≤ (lgStar M:ℝ) ∧ (lgStar M:ℝ) ≤ C * (1 / δ^4)

theorem diagonal_of {U : Params → ℕ → Prop} (hu : UpperBound U)
    (hl : ∀ p : Params, p.small (1/10^24) → ∀ k, U p k → 1/10^35 * p.rate ≤ (lgStar k:ℝ)) :
    Diagonal U := by
  refine ⟨1/10^35,700000,commonThreshold,by norm_num,by norm_num,commonThreshold_pos,
    fun ε he hs => ?_⟩
  have hp := diagonal_small he hs
  obtain ⟨M,hm,hmin,hc⟩ := hu _ (hp.mono (by norm_num))
  rw [← equal_rate]
  exact ⟨M,hm,hmin,hl _ hp _ hm,hc⟩

theorem diagonal : Diagonal FiniteBound :=
  diagonal_of finite_upper (fun _ hp _ hk => finite_lower hp hk)

universe i j
theorem diagonal_weighted : Diagonal KernelBound.{i,j} :=
  diagonal_of weighted_upper (fun _ hp _ hk => weighted_lower hp hk)
end V2

#print axioms V2.diagonal_small
#print axioms V2.diagonal
#print axioms V2.diagonal_weighted
end
end RegularityTowerHeight
