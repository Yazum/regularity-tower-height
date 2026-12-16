import Papers.RegularityTowerHeight.ShoreJoint
import Papers.RegularityTowerHeight.RegularPair

/- v2 §5.1. The old mean on a class is exactly the finite mean with the conditional vertex laws. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {Z U X Y : Type*} [MeasurableSpace Z] [MeasurableSpace U]
    [Fintype X] [Fintype Y] {μ : Measure Z} {ν : Measure U}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set Z} {B : Set U}
    {π : Z → X} {σ : U → Y} {W : X × Y → ℝ} {p : Params}

theorem ticket_mean (hπ : Visible π) (hσ : Visible σ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hW : Bounded W)
    (hab : 0 < μ.real A * ν.real B) :
    Shores.density μ ν (pull W π σ) A B =
      RegularityTowerHeight.volume (tensor (ticket μ π A) (ticket ν σ B)) W := by
  have hf : Test (fun _ : Z => (1:ℝ)) := ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have hg : Test (fun _ : U => (1:ℝ)) := ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have hx (i) : lump μ π A i * 1 = μ.real A * ticket μ π A i := by rw [ticket_joint,mul_one]
  have hy (i) : lump ν σ B i * 1 = ν.real B * ticket ν σ B i := by rw [ticket_joint,mul_one]
  have he := joint_eval (μ := μ) (ν := ν) hπ hσ hA hB hW (f := fun _ => 1) (g := fun _ => 1) hf hg
  rw [integral_rescaled W hx hy] at he
  simp only [mul_one] at he
  change edges μ ν (pull W π σ) A B / _ = _
  rw [he,mul_div_cancel_left₀ _ hab.ne']

theorem ticket_regular (hπ : Visible π) (hσ : Visible σ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hW : Bounded W)
    (hu : 0 < p.u) (hv : 0 < p.v)
    (hab : 0 < μ.real A * ν.real B)
    (hr : fracOK μ ν (pull W π σ) p A B) :
    regularPair W p.u p.v p.ε (ticket μ π A) (ticket ν σ B) := by
  intro x y hx hy
  obtain ⟨f,hf,hf',hf''⟩ := ticket_test hπ hA hx
  obtain ⟨g,hg,hg',hg''⟩ := ticket_test hσ hB hy
  have he := hr _ _ hf hg (by rw [hf'',mul_comm p.u];exact mul_le_mul_of_nonneg_left hx.2 measureReal_nonneg)
    (by rw [hg'',mul_comm p.v];exact mul_le_mul_of_nonneg_left hy.2 measureReal_nonneg)
  rw [hf'',hg'',joint_eval hπ hσ hA hB hW hf hg,integral_rescaled W hf' hg',
    ticket_mean hπ hσ hA hB hW hab] at he
  rw [← centered_at]
  exact center_eval hab (mul_pos (hu.trans_le hx.2) (hv.trans_le hy.2)) he
end Measured
end V2

#print axioms V2.Measured.ticket_mean
#print axioms V2.Measured.ticket_regular
end
end RegularityTowerHeight
