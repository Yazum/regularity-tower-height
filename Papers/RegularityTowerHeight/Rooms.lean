import Papers.RegularityTowerHeight.Rectangles

/- U4–U5. Replace a large submeasure by one of prescribed mass. This also
handles a test of the whole room. The new function is zero on null atoms. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] {δ : ℝ} {μ x : X → ℝ} {ν y : Y → ℝ}

def Submass (μ : X → ℝ) (δ : ℝ) (x : X → ℝ) :=
  (∀ i, 0 ≤ x i ∧ x i ≤ μ i) ∧ δ ≤ ∑ i, x i

def Room (W : X × Y → ℝ) (u v ε : ℝ) (μ : X → ℝ) (ν : Y → ℝ) :=
  ∃ c : ℝ, (0 ≤ c ∧ c ≤ 1) ∧ ∀ x y, Submass μ u x → Submass ν v y →
    |volume (tensor x y) (fun z => W z - c)| ≤ ε * ((∑ i, x i) * ∑ j, y j)

def loss (W : X × Y → ℝ) (u v ε : ℝ) (μ : X → ℝ) (ν : Y → ℝ) : ℝ :=
  if Room W u v ε μ ν then 0 else 1

omit [Fintype X] in
theorem sub_test (h : ∀ i, 0 ≤ x i ∧ x i ≤ μ i) :
    ∃ f, Bounded f ∧ ∀ i, μ i * f i = x i := by
  refine ⟨fun i => x i / μ i,?_,?_⟩
  · intro i
    have hμ := (h i).1.trans (h i).2
    exact ⟨div_nonneg (h i).1 hμ,div_le_one_of_le₀ (h i).2 hμ⟩
  · intro i
    by_cases h0 : μ i = 0
    · have hx := (h i).2.trans_eq h0
      rw [h0,zero_mul,le_antisymm hx (h i).1]
    exact mul_div_cancel₀ _ h0

theorem exact_test (hδ : 0 < δ) (h : Submass μ δ x) :
    ∃ f, Bounded f ∧ volume μ f = δ ∧ ∀ i, μ i * f i = (δ / ∑ j, x j) * x i := by
  have hm := hδ.trans_le h.2
  have hs (i : X) : 0 ≤ (δ / ∑ j, x j) * x i ∧ (δ / ∑ j, x j) * x i ≤ μ i :=
    ⟨mul_nonneg (by positivity) (h.1 i).1,
      (mul_le_of_le_one_left (h.1 i).1 ((div_le_one hm).mpr h.2)).trans (h.1 i).2⟩
  obtain ⟨f,hf,he⟩ := sub_test (x := fun i => (δ / ∑ j, x j) * x i) hs
  refine ⟨f,hf,?_,he⟩
  unfold volume
  simp_rw [he,← mul_sum,div_mul_cancel₀ _ hm.ne']

theorem integral_rescaled {a b : ℝ} {f : X → ℝ} {g : Y → ℝ}
    (D : X × Y → ℝ) (hf : ∀ i, μ i * f i = a * x i) (hg : ∀ j, ν j * g j = b * y j) :
    integral₂ μ ν D f g = a * b * volume (tensor x y) D := by
  rw [volume,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  unfold tensor
  rw [show μ z.1 * ν z.2 * (D z * (f z.1 * g z.2)) =
      (μ z.1 * f z.1) * (ν z.2 * g z.2) * D z by ring,hf,hg]
  ring

theorem room_of_exact {W : X × Y → ℝ} {c : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) (hδ : 0 < δ)
    (h : ∀ f g, Bounded f → Bounded g → volume μ f = δ → volume ν g = δ →
      |integral₂ μ ν (fun z => W z - c) f g| ≤ δ^3 / 2) :
    Room W δ δ (δ/2) μ ν := by
  refine ⟨c,hc,?_⟩
  intro x y hx hy
  obtain ⟨f,hf,hm,ha⟩ := exact_test hδ hx
  obtain ⟨g,hg,hn,hb⟩ := exact_test hδ hy
  have ht := h f g hf hg hm hn
  have hp := hδ.trans_le hx.2
  have hq := hδ.trans_le hy.2
  have hk : 0 < (δ / ∑ i, x i) * (δ / ∑ j, y j) := by positivity
  rw [integral_rescaled _ ha hb,abs_mul,abs_of_pos hk] at ht
  apply le_of_mul_le_mul_left _ hk
  refine ht.trans_eq ?_
  rw [show (δ / ∑ i, x i) * (δ / ∑ j, y j) * (δ/2 * ((∑ i, x i) * ∑ j, y j)) =
    δ/2 * ((δ / ∑ i, x i) * (∑ i, x i) * ((δ / ∑ j, y j) * ∑ j, y j)) by ring,
    div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hq.ne']
  ring

theorem threshold {x A : ℝ} (hδ : 0 < δ) (hx : x^2 ≤ A) (ha : 64 * A ≤ δ^6) :
    x ≤ δ^3 / 8 := by
  by_contra! h
  have hsq := pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ 0)
  linarith only [hsq,hx,ha]

theorem loss_charge {W : X × X → ℝ} {μ ν : X → ℝ} {R A B D c : ℝ}
    (hc : 0 ≤ c ∧ c ≤ 1) (hδ : 0 < δ) (hr : 0 ≤ R) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 ≤ D)
    (h : ∀ f g, Bounded f → Bounded g → volume μ f = δ → volume ν g = δ →
      ∃ x y w : ℝ, x^2 ≤ A ∧ y^2 ≤ B ∧ w^2 ≤ D ∧
        |integral₂ μ ν (fun z => W z - c) f g| ≤ R + x + y + w) :
    δ^6 * loss W δ δ (δ/2) μ ν ≤ 8 * δ^3 * R + 64 * (A + B + D) := by
  unfold loss
  split
  · rw [mul_zero]; positivity
  rename_i hbad
  rw [mul_one]
  by_contra! hlt
  apply hbad
  apply room_of_exact hc hδ
  intro f g hf hg hm hn
  obtain ⟨x,y,w,hx,hy,hw,ht⟩ := h f g hf hg hm hn
  have h0 : 0 ≤ 8 * δ^3 * R := by positivity
  have hh : R ≤ δ^3 / 8 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 8 * δ^3)
    linarith only [ha,hb,hd,hlt]
  have h1 := threshold hδ hx (by linarith only [hlt,h0,hb,hd])
  have h2 := threshold hδ hy (by linarith only [hlt,h0,ha,hd])
  have h3 := threshold hδ hw (by linarith only [hlt,h0,ha,hb])
  exact ht.trans (by linarith only [hh,h1,h2,h3])

#print axioms loss_charge
#print axioms exact_test
#print axioms room_of_exact
end
end RegularityTowerHeight
