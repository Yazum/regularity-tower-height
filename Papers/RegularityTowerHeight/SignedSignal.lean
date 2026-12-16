import Papers.RegularityTowerHeight.RestrictEvent
import Papers.RegularityTowerHeight.Clipping

/- §3.3. A signed clipping identity on the conditional row law, treating both signs at once. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X Y : Type*} [Fintype X] {μ : X → ℝ}
    {W : X × Y → ℝ} {E : X → Prop} {y y' : Y}

theorem swing_signed {g : ℝ} (hg : |g| ≤ 1/4) (z : ℝ) :
    2*g^2*(1-flag (1/4 < |z|)) ≤ g*(clip (z+g) + clip (-z+g) - 1) := by
  rw [pair_identity,flag]
  split
  next =>
    rw [sub_self,mul_zero]
    rcases le_total 0 g with h | h
    · exact mul_nonneg h (swing_nonneg z g h)
    have hn := swing_nonneg z (-g) (neg_nonneg.mpr h)
    unfold swing at hn ⊢
    rw [sub_neg_eq_add,← sub_eq_add_neg] at hn
    exact mul_nonneg_of_nonpos_of_nonpos h (by linarith only [hn])
  next h =>
    unfold swing
    rw [clean (le_of_not_gt h) hg,sub_eq_add_neg z g,
      clean (le_of_not_gt h) (show |-g| ≤ 1/4 by rwa [abs_neg])]
    exact le_of_eq (by ring)

theorem Law.mono_support {f g : X → ℝ} (h : Law μ)
    (hb : ∀ x, μ x ≠ 0 → f x ≤ g x) : volume μ f ≤ volume μ g := by
  refine sum_le_sum fun i _ => ?_
  by_cases hi : μ i = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_left (hb i hi) (h.pos i)

theorem Law.congr_support {f g : X → ℝ} (h : Law μ)
    (hb : ∀ x, μ x ≠ 0 → f x = g x) : volume μ f = volume μ g :=
  le_antisymm (h.mono_support fun x hx => (hb x hx).le)
    (h.mono_support fun x hx => (hb x hx).ge)

theorem zero_signal (hm : Law μ) (he : 0 < event μ E)
    (hw : ∀ x, E x → W (x,y) + W (x,y') = 1) :
    rowMean μ W E y + rowMean μ W E y' = 1 := by
  have hp := given_law hm he
  unfold rowMean
  rw [← vol_add]
  exact (hp.congr_support (g := fun _ => 1)
    (fun x hx => hw x (given_support hx))).trans (hp.const _)

def noiseMass (μ : X → ℝ) (E : X → Prop) (Z : X → Y → ℝ) (y : Y) :=
  event (givenEvent μ E) (fun x => 1/4 < |Z x y|)

theorem one_signal (hm : Law μ) (he : 0 < event μ E)
    {g : ℝ} (hg : |g| ≤ 1/4) (Z : X → Y → ℝ)
    (hw : ∀ x, E x → W (x,y) = clip (Z x y + g) ∧ W (x,y') = clip (-Z x y + g)) :
    2*g^2*(1-noiseMass μ E Z y) ≤ g*(rowMean μ W E y + rowMean μ W E y' - 1) := by
  have hp := given_law hm he
  have h := hp.mono_support (f := fun x => 2*g^2*(1-flag (1/4 < |Z x y|)))
    (g := fun x => g*(W (x,y) + W (x,y') - 1)) (by
      intro x hx
      obtain ⟨h1,h2⟩ := hw x (given_support hx)
      dsimp only
      rw [h1,h2]
      exact swing_signed hg _)
  rw [vol_smul,vol_sub,hp.const,vol_smul,vol_sub,vol_add,hp.const] at h
  exact h

#print axioms swing_signed
#print axioms zero_signal
#print axioms one_signal
end
end RegularityTowerHeight
