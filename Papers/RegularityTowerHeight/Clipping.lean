/- Dot P26-D01, assembled by Miki. Lean pilot by HG coordination and HG Lean. -/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/- L3: flipping one sign. L5: flipping all other signs. -/
set_option autoImplicit false
set_option warningAsError true
namespace RegularityTowerHeight
noncomputable section

def clip (z : ℝ) : ℝ := max 0 (min 1 (1/2 + z))

theorem reflected (z : ℝ) : clip (-z) = 1 - clip z := by
  unfold clip
  simp only [max_def, min_def]
  split_ifs <;> linarith

def swing (z g : ℝ) := clip (z + g) - clip (z - g)

theorem swing_nonneg (z g : ℝ) (g0 : 0 ≤ g) : 0 ≤ swing z g := by
  unfold swing clip
  exact sub_nonneg.mpr (max_le_max le_rfl (min_le_min le_rfl (by linarith)))

theorem clean {z g : ℝ} (hz : |z| ≤ 1/4) (hg : |g| ≤ 1/4) :
    clip (z+g) = 1/2 + (z+g) := by
  rw [abs_le] at hz hg
  unfold clip
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

theorem pair_identity (z g : ℝ) :
    clip (z + g) + clip (-z + g) - 1 = swing z g := by
  rw [show -z + g = -(z - g) by ring, reflected]
  unfold swing
  ring

theorem swing_bound (z g : ℝ) (g0 : 0 ≤ g) (g1 : g ≤ 1/4) :
    2*g*(1-16*z^2) ≤ swing z g := by
  by_cases h : |z| ≤ 1/4
  · have h1 : |g| ≤ 1/4 := by rwa [abs_of_nonneg g0]
    unfold swing
    rw [clean h h1, sub_eq_add_neg z g, clean h (show |-g| ≤ 1/4 by rwa [abs_neg])]
    nlinarith [mul_nonneg g0 (sq_nonneg z)]
  · have hn : 1 - 16*z^2 ≤ 0 := by
      rw [abs_le, not_and_or] at h
      rcases h with h | h <;> nlinarith
    exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hn).trans (swing_nonneg z g g0)

theorem row_average {α : Type*} (s : Finset α) (w z : α → ℝ) (g : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∑ i ∈ s, w i = 1)
    (g0 : 0 ≤ g) (g1 : g ≤ 1/4) :
    2*g*(1-16*∑ i ∈ s, w i*(z i)^2) ≤ ∑ i ∈ s, w i*swing (z i) g := by
  calc
    _ = ∑ i ∈ s, w i*(2*g*(1-16*(z i)^2)) := by
      simp_rw [show ∀ x y : ℝ, x*(2*g*(1-16*y^2)) = 2*g*(x-16*(x*y^2)) from
        fun x y => by ring]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hm, ← Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (swing_bound _ g g0 g1) (hw i hi)

theorem detect {f₁ f₂ loss ε : ℝ} (he : 0 < ε)
    (h : 2*(20*ε)*(1-loss) ≤ f₁-f₂) (hsmall : loss ≤ 1/2) :
    4*ε < |f₁| ∨ 4*ε < |f₂| := by
  by_contra! hbad
  obtain ⟨h₁,h₂⟩ := hbad
  rw [abs_le] at h₁ h₂
  nlinarith

#print axioms reflected
#print axioms swing_nonneg
#print axioms clean
#print axioms pair_identity
#print axioms swing_bound
#print axioms row_average
#print axioms detect
end
end RegularityTowerHeight
