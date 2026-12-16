import Papers.RegularityTowerHeight.Bands

namespace RegularityTowerHeight
open Finset
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

def volume (μ f : X → ℝ) := ∑ x, μ x * f x
def Bounded (f : X → ℝ) := ∀ x, 0 ≤ f x ∧ f x ≤ 1

theorem volume_nonneg {μ f : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hf : Bounded f) :
    0 ≤ volume μ f :=
  sum_nonneg fun x _ => mul_nonneg (hμ x) (hf x).1

theorem zero_volume {μ f : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hf : Bounded f)
    (h : volume μ f = 0) (x : X) : μ x * f x = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hμ i) (hf i).1)).mp h x (mem_univ x)

theorem zero_integral {μ f : X → ℝ} {ν g : Y → ℝ} (D : X × Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hf : Bounded f) (hg : Bounded g)
    (h : volume μ f = 0 ∨ volume ν g = 0) : integral₂ μ ν D f g = 0 := by
  unfold integral₂ dot
  refine sum_eq_zero fun z _ => ?_
  unfold tensor
  rw [show μ z.1 * ν z.2 * (D z * (f z.1 * g z.2)) =
      (μ z.1 * f z.1) * (ν z.2 * g z.2) * D z by ring]
  rcases h with h | h
  · rw [zero_volume hμ hf h,zero_mul,zero_mul]
  · rw [zero_volume hν hg h,mul_zero,zero_mul]

def profile (μ : X → ℝ) (ν : Y → ℝ) (D : X × Y → ℝ) (a : ℝ) (p : ℕ × ℕ) :=
  C μ ν D (cap a p.1) (cap a p.2) ^ 2

theorem profile_nonneg (μ : X → ℝ) (ν : Y → ℝ) (D : X × Y → ℝ) (a : ℝ) (p : ℕ × ℕ) :
    0 ≤ profile μ ν D a p := sq_nonneg _

theorem local_integral_sq {μ f : X → ℝ} {ν g : Y → ℝ} {a b : ℝ} (D : X × Y → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hf : TestAt μ f a) (hg : TestAt ν g b) :
    |integral₂ μ ν D f g|^2 ≤ (a*b) * C μ ν D a b ^ 2 := by
  have h := value_le_C D ha.le hb.le hf hg
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,div_pow,Real.sq_sqrt (mul_pos ha hb).le,div_le_iff₀ (mul_pos ha hb)] at hsq
  rw [sq_abs,mul_comm]
  exact hsq

theorem adapt {μ f : X → ℝ} {δ b : ℝ} (hb : 0 < b) (i u : ℕ) (hf : Bounded f)
    (hu : level b i * volume μ f ≤ cap δ u) :
    TestAt μ f (cap (δ/b) (i+u)) := by
  rw [← level_cap hb i u] at hu
  exact ⟨hf,le_of_mul_le_mul_left hu (level_pos hb i)⟩

theorem layer_estimate {μ f : X → ℝ} {ν g : Y → ℝ} {δ b : ℝ}
    (D : X × Y → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hd : 0 < δ) (hb : 0 < b) (i j : ℕ) (hf : Bounded f) (hg : Bounded g)
    (hp : level b i * volume μ f ≤ δ) (hq : level b j * volume ν g ≤ δ) :
    (level b i * level b j * |integral₂ μ ν D f g|)^2 ≤
      (level b i * volume μ f + level b j * volume ν g) *
        (δ * (level b i * level b j * smooth (profile μ ν D (δ/b)) (i,j))) := by
  have hi := level_pos hb i
  have hj := level_pos hb j
  have hf₀ := volume_nonneg hμ hf
  have hg₀ := volume_nonneg hν hg
  have hsum := add_nonneg (mul_nonneg hi.le hf₀) (mul_nonneg hj.le hg₀)
  have hs := smooth_nonneg (profile_nonneg μ ν D (δ/b)) (i,j)
  by_cases h : volume μ f = 0 ∨ volume ν g = 0
  · rw [zero_integral D hμ hν hf hg h,abs_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hsum (mul_nonneg hd.le (mul_nonneg (mul_pos hi hj).le hs))
  obtain ⟨hf',hg'⟩ := not_or.mp h
  obtain ⟨u,hu,hu'⟩ := dyadic_band (mul_pos hi (lt_of_le_of_ne hf₀ (Ne.symm hf'))) hp
  obtain ⟨v,hv,hv'⟩ := dyadic_band (mul_pos hj (lt_of_le_of_ne hg₀ (Ne.symm hg'))) hq
  have ha := div_pos hd hb
  have hloc := local_integral_sq D (cap_pos ha _) (cap_pos ha _)
    (adapt hb i u hf hu) (adapt hb j v hg hv)
  let F := profile μ ν D (δ/b)
  have hF : ∀ p, 0 ≤ F p := profile_nonneg _ _ _ _
  have hK := kernel_le_smooth hF (scale_finite hμ hν D ha ha) (i,j) (i+u,j+v)
  let s := level b i * volume μ f + level b j * volume ν g
  calc
    _ = (level b i * level b j)^2 * |integral₂ μ ν D f g|^2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hloc (sq_nonneg (level b i * level b j))
    _ = level b i * level b j * ((cap δ u * cap δ v) * F (i+u,j+v)) := by
      rw [← level_cap hb i u,← level_cap hb j v]
      simp only [F,profile]
      ring
    _ ≤ level b i * level b j * ((s*δ*kernelWeight (i,j) (i+u,j+v)) * F (i+u,j+v)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (two_bands hd hu' hv' i j) (hF _)) (mul_pos hi hj).le
    _ = s * (δ * (level b i * level b j * (kernelWeight (i,j) (i+u,j+v) * F (i+u,j+v)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hK (mul_pos hi hj).le) hd.le) hsum

#print axioms layer_estimate
end
end RegularityTowerHeight
