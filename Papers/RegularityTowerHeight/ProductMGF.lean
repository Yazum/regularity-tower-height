import Papers.RegularityTowerHeight.FiniteHoeffding
import Papers.RegularityTowerHeight.CoordinateExposure

/- v2 (3.2). Expose one variable at a time and iterate the exact centered MGF bound. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Real Function
variable {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
  {w : I → Ω → ℝ} {c : I → ℝ}

omit [Fintype I] in
theorem expose_step (hw : ∀ i, Law (w i)) {f : (I → Ω) → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hf : Influence c f) (i : I) (x : I → Ω) (t b : ℝ) :
    averageAt w i (fun z => exp (t*(f z - b))) x ≤
      exp ((c i)^2*t^2/8) * exp (t*(averageAt w i f x - b)) := by
  let g := fun y => f (update x i y)
  have hg (y z) : g y - g z ≤ c i :=
    hf i _ _ fun j hj => by simp [update_of_ne hj]
  have hu := finite_hoeffding (hw i) g (hc i) hg t
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (exp_pos _).le)
  rw [← vol_smul]
  refine le_of_eq (congrArg (volume (w i)) (funext fun y => ?_))
  change exp (t*(g y - b)) = exp (t*(volume (w i) g - b)) * exp (t*(g y - volume (w i) g))
  rw [← exp_add]
  congr 1
  ring

theorem product_mgf (hw : ∀ i, Law (w i)) (hc : ∀ i, 0 ≤ c i)
    (t : ℝ) (S : Finset I) (f : (I → Ω) → ℝ) (hf : Influence c f) (hs : Reads S f) :
    volume (productLaw w) (fun x => exp (t*(f x - volume (productLaw w) f))) ≤
      exp ((∑ i ∈ S, (c i)^2)*t^2/8) := by
  have h := prod_law hw
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have he (x : I → Ω) : f x = volume (productLaw w) f := by
      refine (h.const (f x)).symm.trans (congrArg _ (funext fun y => ?_))
      exact hs _ _ (by simp)
    have hz (x : I → Ω) : f x - volume (productLaw w) f = 0 := sub_eq_zero.mpr (he x)
    simp only [hz,mul_zero,exp_zero,h.const,sum_empty,zero_mul,zero_div,le_refl]
  | @insert i S hi ih =>
    have hu := ih (averageAt w i f) (hf.average hw i) hs.erase
    rw [average_total hw i f] at hu
    rw [← average_total hw i (fun x => exp (t*(f x - volume (productLaw w) f)))]
    refine (h.mono fun x => expose_step hw hc hf i x t _).trans ?_
    rw [vol_smul]
    refine (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans_eq ?_
    rw [← exp_add,sum_insert hi]
    congr 1
    ring
end V2

#print axioms V2.expose_step
#print axioms V2.product_mgf
end
end RegularityTowerHeight
