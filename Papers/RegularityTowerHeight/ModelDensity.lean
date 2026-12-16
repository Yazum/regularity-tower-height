import Papers.RegularityTowerHeight.TicketMean
import Papers.RegularityTowerHeight.MeasureTable

/- v2 §5.1. A representative of mass 1/m has exactly the prescribed distribution across observations. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype I] [Fintype J] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : X → I} {σ : Y → J} {W V : X × Y → ℝ} {D : I × J → ℝ}
    {A S : Set X} {B T : Set Y} {ξ : ℝ}
variable {a : I → ℝ} {b : J → ℝ} {m : ℕ} {u v ε : ℝ}

def Models (μ : Measure X) (π : X → I) (m : ℕ) (A : Set X) (a : I → ℝ) :=
  MeasurableSet A ∧ μ.real A = 1/m ∧ lump μ π A = fun i => a i / m

theorem model_test (hm : 0 < m) (hπ : Visible π) (ha : Models μ π m A a)
    (hs : S ⊆ A) (hS : MeasurableSet S) (hu : u * μ.real A ≤ μ.real S) :
    Submass a u (fun i => m * lump μ π S i) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨fun i => ⟨mul_nonneg hm'.le measureReal_nonneg,?_⟩,?_⟩
  · have he : lump μ π S i ≤ lump μ π A i :=
      measureReal_mono (fun _ h => ⟨hs h.1,h.2⟩ : fibre π S i ⊆ fibre π A i)
    rw [ha.2.2] at he
    exact (mul_le_mul_of_nonneg_left he hm'.le).trans_eq (mul_div_cancel₀ _ hm'.ne')
  rw [← mul_sum,label_size hπ S hS]
  rw [ha.2.1,← mul_div_assoc,mul_one,div_le_iff₀ hm',mul_comm _ (m:ℝ)] at hu
  exact hu

theorem model_center (hm : 0 < m) (hπ : Visible π) (hσ : Visible σ) (hd : Bounded D)
    (ha : Models μ π m A a) (hb : Models ν σ m B b) :
    Shores.density μ ν (pull D π σ) A B =
      RegularityTowerHeight.volume (tensor a b) D := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have he := ticket_mean hπ hσ ha.1 hb.1 hd (μ := μ) (ν := ν)
    (by rw [ha.2.1,hb.2.1]; positivity)
  rw [he]
  have hx : ticket μ π A = a := by
    funext i
    rw [ticket,ha.2.1,if_neg (by positivity),ha.2.2]
    field_simp
  have hy : ticket ν σ B = b := by
    funext i
    rw [ticket,hb.2.1,if_neg (by positivity),hb.2.2]
    field_simp
  rw [hx,hy]

theorem model_density (hm : 0 < m) (hπ : Visible π) (hσ : Visible σ)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hd : Bounded D)
    (hs : 0 < μ.real S) (ht : 0 < ν.real T) :
    Shores.density μ ν (pull D π σ) S T =
      RegularityTowerHeight.volume
        (tensor (fun i => m * lump μ π S i) (fun j => m * lump ν σ T j)) D /
        ((∑ i, m * lump μ π S i)*(∑ j, m * lump ν σ T j)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  change edges μ ν (pull D π σ) S T / _ = _
  rw [pull_edges hπ hσ hS hT hd,← mul_sum,← mul_sum,label_size hπ _ hS,label_size hσ _ hT]
  have he : RegularityTowerHeight.volume
      (tensor (fun i => m * lump μ π S i) (fun j => m * lump ν σ T j)) D =
        (m:ℝ)^2 * RegularityTowerHeight.volume (tensor (lump μ π S) (lump ν σ T)) D := by
    unfold RegularityTowerHeight.volume tensor
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  field_simp
end Measured
end V2

#print axioms V2.Measured.model_test
#print axioms V2.Measured.model_center
#print axioms V2.Measured.model_density
end
end RegularityTowerHeight
