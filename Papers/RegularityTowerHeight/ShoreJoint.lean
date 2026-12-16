import Papers.RegularityTowerHeight.ShoreTicket

/- §5.1. Submeasures of the two posterior laws lift to admissible fractional tests. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores
variable {Z U X Y : Type*} [MeasurableSpace Z] [MeasurableSpace U]
    [Fintype X] [Fintype Y] {μ : Measure Z} {ν : Measure U}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set Z} {B : Set U}
    {π : Z → X} {σ : U → Y} {W : X × Y → ℝ} {p : Params}

def pull (W : X × Y → ℝ) (π : Z → X) (σ : U → Y) (z : Z × U) := W (π z.1,σ z.2)

theorem joint_eval (hπ : Visible π) (hσ : Visible σ) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hW : Bounded W) {f : X → ℝ} {g : Y → ℝ}
    (hf : Test (fun z => f (π z))) (hg : Test (fun w => g (σ w))) :
    edges μ ν (fun z => pull W π σ z * (f (π z.1) * g (σ z.2))) A B =
      integral₂ (lump μ π A) (lump ν σ B) W f g := by
  have hw : Kernel (pull W π σ) := ⟨((hπ.pair hσ).test hW).1,fun _ => hW _⟩
  have h := (hw.leftTest hf).rightTest hg
  let F := fun w : X × Y => W w * (f w.1 * g w.2)
  have hi : Integrable (fun z : Z × U => F (π z.1,σ z.2)) (μ.prod ν) := by
    simpa only [F,pull,mul_assoc] using bounded_int h.meas h.bounds (μ.prod ν)
  have he := (hπ.pair hσ).eval (hA.prod hB) F hi
  simp only [lump_pair] at he
  exact he

theorem center_eval {x : X → ℝ} {y : Y → ℝ} {a b c ε : ℝ} (hab : 0 < a*b)
    (hxy : 0 < (∑ i, x i) * ∑ j, y j)
    (h : |a*b*RegularityTowerHeight.volume (tensor x y) W /
          ((a*∑ i, x i)*(b*∑ j, y j)) - c| ≤ ε) :
    |RegularityTowerHeight.volume (tensor x y) (fun z => W z - c)| ≤
      ε * ((∑ i, x i)*∑ j, y j) := by
  rw [mul_mul_mul_comm a _ b _,mul_div_mul_left _ _ hab.ne',
    div_sub' hxy.ne',abs_div,abs_of_pos hxy,div_le_iff₀ hxy] at h
  have ht : ∑ z, tensor x y z = (∑ i, x i) * ∑ j, y j := by
    simp only [tensor,Fintype.sum_prod_type,← mul_sum,← sum_mul]
  simpa only [RegularityTowerHeight.volume,mul_sub,sum_sub_distrib,← sum_mul,ht] using h

theorem ticket_room (hπ : Visible π) (hσ : Visible σ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hW : Bounded W)
    (hu : 0 < p.u) (hv : 0 < p.v)
    (hab : 0 < μ.real A * ν.real B)
    (hr : fracOK μ ν (pull W π σ) p A B) :
    Room W p.u p.v p.ε (ticket μ π A) (ticket ν σ B) := by
  have hw : Kernel (pull W π σ) := ⟨((hπ.pair hσ).test hW).1,fun _ => hW _⟩
  have hb := hw.edge_bounds μ ν A B
  refine ⟨density μ ν (pull W π σ) A B,
    ⟨div_nonneg hb.1 hab.le,(div_le_one hab).mpr hb.2⟩,?_⟩
  intro x y hx hy
  obtain ⟨f,hf,hf',hf''⟩ := ticket_test hπ hA hx
  obtain ⟨g,hg,hg',hg''⟩ := ticket_test hσ hB hy
  have he := hr _ _ hf hg (by rw [hf'',mul_comm p.u];exact mul_le_mul_of_nonneg_left hx.2 measureReal_nonneg)
    (by rw [hg'',mul_comm p.v];exact mul_le_mul_of_nonneg_left hy.2 measureReal_nonneg)
  rw [hf'',hg'',joint_eval hπ hσ hA hB hW hf hg,integral_rescaled W hf' hg'] at he
  exact center_eval hab (mul_pos (hu.trans_le hx.2) (hv.trans_le hy.2)) he

end Shores

#print axioms Shores.joint_eval
#print axioms Shores.center_eval
#print axioms Shores.ticket_room
end
end RegularityTowerHeight
