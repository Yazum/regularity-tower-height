import Papers.RegularityTowerHeight.SiteTrials
import Papers.RegularityTowerHeight.SiteMix
import Papers.RegularityTowerHeight.RestrictEvent

/- §3.4. Rectangular site assignments. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {s : ℕ} {Ω J : Type*} [Fintype Ω] [Fintype J] {ξ : ℝ} {w : Ω → ℝ}

theorem site_selection (h : SiteBudget s ξ) (hj : Fintype.card J ≤ s) (hw : Law w)
    (F : J → Ω → Prop) (M : Cell s → Prop) :
    ∃ a : Cell s → Ω, ∀ j, SiteErrors
      (fun z => if M z then flag (F j (a z)) - event w (F j) else 0) ξ := by
  let f := fun j z b => if M z then flag (F j b) - event w (F j) else 0
  have hf (j i b) : |f j i b| ≤ 1 := by
    unfold f
    split
    · rw [abs_le]
      constructor <;> linarith [flag_bounds (F j b),hw.event_bounds (F j)]
    · norm_num
  have hc (j i) : volume w (f j i) = 0 := by
    by_cases hi : M i
    · have he : f j i = fun b => flag (F j b) - event w (F j) := by funext b;simp [f,hi]
      rw [he,vol_sub,hw.const]
      exact sub_self _
    rw [show f j i = fun _ => 0 by funext b;simp [f,hi],hw.const]
  exact sample_sites h hj hw f hf hc

theorem SiteErrors.transpose {D : Cell s → ℝ} (h : SiteErrors D ξ) :
    SiteErrors (fun z => D z.swap) ξ := by
  refine ⟨h.col,h.row,fun A B => ?_⟩
  rw [sum_comm]
  exact h.cut B A

theorem SiteErrors.bound {U : Fin s → Fin s → Prop} {α : ℝ} (hξ : 0 ≤ ξ)
    (h : SiteErrors (fun z : Cell s => flag (U z.1 z.2) - α) ξ) : SiteBound U α ξ := by
  constructor
  · intro A B
    exact (h.cut A B).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  intro i
  have hr := h.row i
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hr
  rw [mul_comm α]
  exact hr.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

theorem rectangular_sites (h : SiteBudget s ξ) (hj : Fintype.card J ≤ s) (hw : Law w)
    (F : J → Ω → Prop) :
    ∃ a : Fin s → Fin s → Ω, ∀ j, SiteBound (fun i k => F j (a i k)) (event w (F j)) ξ ∧
      SiteBound (fun i k => F j (a k i)) (event w (F j)) ξ := by
  obtain ⟨a,ha⟩ := site_selection h hj hw F (fun _ => True)
  simp only [if_true] at ha
  exact ⟨fun i k => a (i,k),fun j => ⟨SiteErrors.bound h.low.le (ha j),
    SiteErrors.bound h.low.le (ha j).transpose⟩⟩

#print axioms site_selection
#print axioms SiteErrors.bound
#print axioms rectangular_sites
end
end RegularityTowerHeight
