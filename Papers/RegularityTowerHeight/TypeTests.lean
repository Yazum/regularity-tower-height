import Papers.RegularityTowerHeight.SplitLaw

/- §§3–5. Tests of the finite types lift through any refinement, including replica indices. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {μ : X → ℝ} {ν : Y → ℝ} {W : A × B → ℝ} {u v ε : ℝ}

theorem image_total (μ : X → ℝ) (f : X → A) : ∑ a, imageMass μ f a = ∑ x, μ x := by
  simpa only [volume,mul_one] using vol_image μ f (fun _ => 1)

theorem lift_submass (h : Law μ) (f : X → A) {x : A → ℝ}
    (hx : Submass (imageMass μ f) u x) :
    ∃ y, Submass μ u y ∧ imageMass y f = x ∧ (∑ i, y i) = ∑ a, x a := by
  obtain ⟨g,hg,he⟩ := sub_test hx.1
  let y := fun i => μ i * g (f i)
  have hk : imageMass y f = x := by
    funext a
    rw [← he a,imageMass,imageMass,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases ht : f i = a <;> simp [ht,y]
  have hs := (image_total y f).symm.trans (by rw [hk])
  refine ⟨y,⟨fun i => ?_,hx.2.trans_eq hs.symm⟩,hk,hs⟩
  exact ⟨mul_nonneg (h.pos i) (hg _).1,mul_le_of_le_one_right (h.pos i) (hg _).2⟩

theorem Room.image (h : Law μ) (h' : Law ν) (f : X → A) (g : Y → B)
    (hr : Room (fun z => W (f z.1,g z.2)) u v ε μ ν) :
    Room W u v ε (imageMass μ f) (imageMass ν g) := by
  obtain ⟨c,hc,hr⟩ := hr
  refine ⟨c,hc,?_⟩
  intro x y hx hy
  obtain ⟨r,h1,rfl,h2⟩ := lift_submass h f hx
  obtain ⟨s,h3,rfl,h4⟩ := lift_submass h' g hy
  rw [volume_image₂,← h2,← h4]
  exact hr r s h1 h3

theorem SplitLaw.cost_image (P : SplitLaw μ) (Q : SplitLaw ν)
    (f : X → A) (g : Y → B) (W : A × B → ℝ) (u v ε : ℝ) :
    (P.image f).cost (Q.image g) W u v ε ≤
      P.cost Q (fun z => W (f z.1,g z.2)) u v ε := by
  refine P.prior.mono fun i => Q.prior.mono fun j => ?_
  change loss W u v ε (imageMass (P.post i) f) (imageMass (Q.post j) g) ≤ _
  unfold loss
  split
  · split <;> norm_num
  next hh =>
    rw [if_neg fun h => hh (Room.image (P.conditional i) (Q.conditional j) f g h)]

theorem SplitLaw.cost_mono (P : SplitLaw μ) (Q : SplitLaw ν)
    (W : X × Y → ℝ) {a b e : ℝ} (hu : u ≤ a) (hv : v ≤ b) (he : ε ≤ e) :
    P.cost Q W a b e ≤ P.cost Q W u v ε := by
  refine P.prior.mono fun i => Q.prior.mono fun j => ?_
  change loss W a b e (P.post i) (Q.post j) ≤ loss W u v ε (P.post i) (Q.post j)
  unfold loss
  split
  · split <;> norm_num
  next hh =>
    rw [if_neg]
    rintro ⟨c,hc,ht⟩
    refine hh ⟨c,hc,fun x y hx hy => ?_⟩
    exact (ht x y ⟨hx.1,hu.trans hx.2⟩ ⟨hy.1,hv.trans hy.2⟩).trans
      (mul_le_mul_of_nonneg_right he (mul_nonneg (sum_nonneg fun i _ => (hx.1 i).1)
        (sum_nonneg fun j _ => (hy.1 j).1)))

#print axioms lift_submass
#print axioms Room.image
#print axioms SplitLaw.cost_image
#print axioms SplitLaw.cost_mono
end
end RegularityTowerHeight
