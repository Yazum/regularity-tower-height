import Papers.RegularityTowerHeight.SplitLaw

/- §1.4, eq:loc. On each class pair take a center for all tests or pay its full weight. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
    {a ε c : ℝ} {W : X × Y → ℝ} {f : X → ℝ} {g : Y → ℝ}

theorem uniform_error (hm : Law μ) (hn : Law ν) (hw : Bounded W) (hc : 0 ≤ c ∧ c ≤ 1)
    (hf : Bounded f) (hg : Bounded g) :
    |integral₂ μ ν (fun z => W z - c) f g| ≤ volume μ f * volume ν g := by
  have h := integral_major hm hn hf hg (M := fun _ => 1) (D := fun z => W z - c)
    (by intro x y _ _;rw [abs_le];constructor <;> linarith [hw (x,y)])
  simpa only [dot,one_mul] using h

def CutBound (μ : X → ℝ) (ν : Y → ℝ) (W : X × Y → ℝ) (c b : ℝ) :=
  ∀ f g, Bounded f → Bounded g → |integral₂ μ ν (fun z => W z - c) f g| ≤ b

theorem Room.test_bound (hr : Room W a a ε μ ν) (hm : Law μ) (hn : Law ν) :
    ∃ c, (0 ≤ c ∧ c ≤ 1) ∧ ∀ f g, Bounded f → Bounded g →
      a ≤ volume μ f → a ≤ volume ν g →
        |integral₂ μ ν (fun z => W z - c) f g| ≤ ε * (volume μ f * volume ν g) := by
  obtain ⟨c,hc,hr⟩ := hr
  refine ⟨c,hc,?_⟩
  intro f g hf hg ha hb
  let x := fun i => μ i * f i
  let y := fun j => ν j * g j
  have hx : Submass μ a x := ⟨fun i => ⟨mul_nonneg (hm.pos _) (hf _).1,
    mul_le_of_le_one_right (hm.pos _) (hf _).2⟩,ha⟩
  have hy : Submass ν a y := ⟨fun i => ⟨mul_nonneg (hn.pos _) (hg _).1,
    mul_le_of_le_one_right (hn.pos _) (hg _).2⟩,hb⟩
  have he (i : X) : μ i * f i = 1 * x i := (one_mul _).symm
  have hd (j : Y) : ν j * g j = 1 * y j := (one_mul _).symm
  rw [integral_rescaled _ he hd,one_mul,one_mul]
  exact hr x y hx hy

theorem local_certificate (hm : Law μ) (hn : Law ν) (hw : Bounded W)
    (ha : 0 ≤ a) (he : 0 ≤ ε) :
    ∃ c, (0 ≤ c ∧ c ≤ 1) ∧
      CutBound μ ν W c (loss W a a ε μ ν + max a ε) := by
  have hb (f g) (hf : Bounded f) (hg : Bounded g) :
      volume μ f * volume ν g ≤ 1 := by
    exact (mul_le_of_le_one_right (volume_nonneg hm.pos hf) (hn.test_le hg)).trans (hm.test_le hf)
  unfold loss
  split
  next hr =>
    obtain ⟨c,hc,ht⟩ := hr.test_bound hm hn
    rw [zero_add]
    refine ⟨c,hc,fun f g hf hg => ?_⟩
    rcases le_total (volume μ f) a with hl | hl
    · exact (uniform_error hm hn hw hc hf hg).trans ((mul_le_of_le_one_right
        (volume_nonneg hm.pos hf) (hn.test_le hg)).trans (hl.trans (le_max_left _ _)))
    rcases le_total (volume ν g) a with hs | hs
    · exact (uniform_error hm hn hw hc hf hg).trans ((mul_le_of_le_one_left
        (volume_nonneg hn.pos hg) (hm.test_le hf)).trans (hs.trans (le_max_left _ _)))
    exact (ht f g hf hg hl hs).trans
      ((mul_le_of_le_one_right he (hb f g hf hg)).trans (le_max_right _ _))
  next =>
    refine ⟨0,⟨le_rfl,zero_le_one⟩,fun f g hf hg => ?_⟩
    exact (uniform_error hm hn hw ⟨le_rfl,zero_le_one⟩ hf hg).trans
      ((hb f g hf hg).trans (le_add_of_nonneg_right (ha.trans (le_max_left _ _))))

#print axioms uniform_error
#print axioms Room.test_bound
#print axioms local_certificate
end
end RegularityTowerHeight
