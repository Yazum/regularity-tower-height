import Papers.RegularityTowerHeight.Posterior

/- Finite product tests and an envelope which only depends on the first input. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
  (μ : X → ℝ) (ν : Y → ℝ) (D E : X × Y → ℝ) (f : X → ℝ) (g : Y → ℝ)

theorem integral_sub :
    integral₂ μ ν (fun z => D z - E z) f g =
      integral₂ μ ν D f g - integral₂ μ ν E f g := by
  simp only [integral₂,dot,sub_mul,mul_sub,sum_sub_distrib]

theorem integral_const (c : ℝ) :
    integral₂ μ ν (fun _ => c) f g = c * (volume μ f * volume ν g) := by
  have h := tensor_dot μ ν (fun _ => c) f (fun _ => 1) g
  rw [show tensor (fun _ : X => c) (fun _ : Y => (1:ℝ)) = fun _ => c by funext; simp [tensor]] at h
  rw [integral₂]
  change dot (tensor μ ν) (fun _ => c) (tensor f g) = _
  rw [h]
  change volume μ (fun x => c * f x) * dot ν (fun _ => 1) g = _
  rw [vol_smul μ f c]
  simp only [dot,volume,one_mul,mul_assoc]

theorem integral_swap :
    integral₂ μ ν D f g = integral₂ ν μ (fun z => D z.swap) g f := by
  unfold integral₂ dot
  rw [← Equiv.sum_comp (Equiv.prodComm X Y) (fun z =>
    tensor ν μ z * (D z.swap * tensor g f z))]
  exact sum_congr rfl fun z _ => by
    simp only [tensor,Equiv.prodComm_apply,Prod.swap_swap,
      Prod.fst_swap,Prod.snd_swap]
    ring

theorem integral_blend (d e : I → ℝ) (a : I → X → ℝ) (b : I → Y → ℝ) :
    integral₂ (blend d a) (blend e b) D f g =
      ∑ i, ∑ j, d i * e j * integral₂ (a i) (b j) D f g := by
  unfold integral₂ dot
  simp only [tensor,blend]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem Law.test_le {μ f : X → ℝ} (h : Law μ) (hf : Bounded f) :
    volume μ f ≤ 1 := (h.mono (g := fun _ => 1) fun x => (hf x).2).trans_eq (h.const _)

theorem integral_major {μ f M : X → ℝ} {ν g : Y → ℝ} {D : X × Y → ℝ}
    (hm : Law μ) (hn : Law ν) (hf : Bounded f) (hg : Bounded g)
    (h : ∀ x y, μ x ≠ 0 → ν y ≠ 0 → |D (x,y)| ≤ M x) :
    |integral₂ μ ν D f g| ≤ dot μ M f * volume ν g := by
  have hvol : volume ν g = dot ν (fun _ => 1) g := by simp [volume,dot]
  rw [hvol,← tensor_dot]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  rintro ⟨x,y⟩ _
  simp only [tensor,mul_one]
  by_cases hx : μ x = 0
  · simp [hx]
  by_cases hy : ν y = 0
  · simp [hy]
  have hw := mul_nonneg (hm.pos x) (hn.pos y)
  have hv := mul_nonneg (hf x).1 (hg y).1
  rw [abs_mul,abs_of_nonneg hw,abs_mul,abs_of_nonneg hv]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h x y hx hy) hv) hw

theorem integral_uniform {μ f : X → ℝ} {ν g : Y → ℝ} {D : X × Y → ℝ} {ξ : ℝ}
    (hm : Law μ) (hn : Law ν) (hf : Bounded f) (hg : Bounded g) (hξ : 0 ≤ ξ)
    (h : ∀ z, |D z| ≤ ξ) : |integral₂ μ ν D f g| ≤ ξ := by
  refine (integral_major (M := fun _ => ξ) hm hn hf hg (fun x y _ _ => h (x,y))).trans ?_
  change volume μ (fun x => ξ * f x) * volume ν g ≤ _
  rw [vol_smul μ f]
  exact (mul_le_mul (mul_le_of_le_one_right hξ (hm.test_le hf)) (hn.test_le hg)
    (volume_nonneg hn.pos hg) hξ).trans_eq (mul_one _)

#print axioms integral_const
#print axioms integral_swap
#print axioms integral_blend
#print axioms integral_major
#print axioms integral_uniform
end
end RegularityTowerHeight
