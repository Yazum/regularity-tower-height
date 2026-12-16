import Papers.RegularityTowerHeight.LowerRate
import Papers.RegularityTowerHeight.IndependentObstruction
import Papers.RegularityTowerHeight.KernelObstruction
import Papers.RegularityTowerHeight.ShoreUpper

/- Theorem 1.2, auxiliary coordinates allowed. v2 lower bound combined with the previously proved weighted upper bound. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Shores
universe i j
variable {p : Params}

theorem scaled_obstruction (h : p.small (1/10^24)) {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 10) :
    Nonempty (Obstruction (t*threshold p) (t*p.b) (t*p.ε) (obstructionSize p t)) :=
  independent_obstruction (tiny_scale h ht ht')

theorem weighted_lower (h : p.small (1/10^24)) {k : ℕ} (hk : KernelBound.{i,j} p k) :
    1/10^35 * p.rate ≤ (lgStar k:ℝ) := by
  have hx : Nonempty (Obstruction (threshold p) p.b p.ε (obstructionSize p 1)) := by
    simpa only [one_mul] using scaled_obstruction h (t := 1) le_rfl (by norm_num)
  obtain ⟨O⟩ := hx
  have hc := uniform_counts O.X
  have hp := Fintype.card_pos (α := O.X)
  exact cutoff_rate h (t := 1) le_rfl (by norm_num)
    (O.forces.weighted O.bounded hc hp hc hp h.1 (le_max_left _ _)
      (le_max_right _ _) le_rfl le_rfl hk)

theorem optimal_of_both {V : Params → ℕ → Prop} (hu : UpperBound V)
    (hl : ∀ p : Params, p.small (1/10^24) → ∀ k, V p k → 1/10^35 * p.rate ≤ (lgStar k:ℝ)) :
    Optimal V := by
  refine ⟨1/10^35,700000,1/10^24,by norm_num,by norm_num,by norm_num,fun p hp => ?_⟩
  obtain ⟨M,hM,hmin,hsize⟩ := hu p (hp.mono (by norm_num))
  exact ⟨M,hM,hmin,hl p hp M hM,hsize⟩

theorem weighted_optimal : Optimal KernelBound.{i,j} :=
  optimal_of_both weighted_upper (fun _ hp _ hk => weighted_lower hp hk)
end V2

#print axioms V2.scaled_obstruction
#print axioms V2.weighted_lower
#print axioms V2.weighted_optimal
end
end RegularityTowerHeight
