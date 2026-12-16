import Papers.RegularityTowerHeight.Adaptive

/- Independent shuffles on the two sides. Within a shuffle the entries
may be dependent. Only the one-coordinate, mass-weighted laws are used. -/
namespace RegularityTowerHeight
open Finset
noncomputable section

variable {Ω I X Y : Type*} [Fintype Ω] [Fintype I] [Fintype X] [Fintype Y]

def mean₂ (p : Ω → ℝ) (f : Ω → Ω → ℝ) :=
  ∑ s, p s * ∑ t, p t * f s t

theorem mean₂_mono {p : Ω → ℝ} (hp : ∀ s, 0 ≤ p s) {f g : Ω → Ω → ℝ}
    (h : ∀ s t, f s t ≤ g s t) : mean₂ p f ≤ mean₂ p g :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h s t) (hp t)) (hp s)

theorem mean₂_sum (p : Ω → ℝ) (f : I → Ω → Ω → ℝ) :
    mean₂ p (fun s t => ∑ i, f i s t) = ∑ i, mean₂ p (f i) := by
  unfold mean₂
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset I))]
  exact sum_congr rfl fun s _ => sum_comm

theorem mean₂_mul (p : Ω → ℝ) (f : Ω → Ω → ℝ) (c : ℝ) :
    mean₂ p (fun s t => c * f s t) = c * mean₂ p f := by
  unfold mean₂
  simp_rw [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mean₂_product (p f g : Ω → ℝ) (c : ℝ) :
    mean₂ p (fun s t => f s * g t * c) = volume p f * volume p g * c := by
  unfold mean₂ volume
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum, mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

structure Shuffle (p : Ω → ℝ) (d : Ω → I → ℝ) (r : ℕ) (b B : ℝ) : Prop where
  pos : ∀ s, 0 ≤ p s
  prob : ∑ s, p s = 1
  support : ∀ s i, InLevels r b (d s i)
  total : ∀ s, ∑ i, d s i = 1
  exposure : ∀ i (j : Fin r), volume p (fun s => charge b (d s i) j) ≤ B

variable {p : Ω → ℝ} {d : Ω → I → ℝ} {r : ℕ} {b B δ : ℝ}
    {μ : I → X → ℝ} {ν : I → Y → ℝ} (D : I → X × Y → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hν : ∀ i y, 0 ≤ ν i y)

theorem mean_envelope (h : Shuffle p d r b B) (hb : 0 < b) (hB : 0 ≤ B)
    (i : I) {F : ℕ × ℕ → ℝ} (hF : ∀ q, 0 ≤ F q) :
    mean₂ p (fun s t => envelope r b (d s i) (d t i) F) ≤
      B^2 * ∑ q : Grid r r, smooth F (q.1,q.2) := by
  unfold envelope
  rw [mean₂_sum p (fun q : Grid r r => fun s t =>
    charge b (d s i) q.1 * charge b (d t i) q.2 * smooth F (q.1,q.2)),mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [mean₂_product p (fun s => charge b (d s i) q.1) (fun t => charge b (d t i) q.2),sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (h.exposure i q.1) (h.exposure i q.2)
    (sum_nonneg fun t _ => mul_nonneg (h.pos t) (charge_nonneg hb _ _)) hB)
    (smooth_nonneg hF _)

def energy (μ : I → X → ℝ) (ν : I → Y → ℝ) (D : I → X × Y → ℝ) :=
  ∑ i, dot (tensor (μ i) (ν i)) (D i) (D i)

include hμ hν in
theorem mean_control (h : Shuffle p d r b B) (hδ : 0 < δ) (hb : 0 < b) (hB : 0 ≤ B) :
    mean₂ p (fun s t => control μ ν D δ b r (d s) (d t)) ≤
      8192 * δ^2 * B^2 * energy μ ν D := by
  let E := fun i s t => envelope r b (d s i) (d t i) (profile (μ i) (ν i) (D i) (δ/b))
  change mean₂ p (fun s t => 2 * δ^2 * ∑ i, E i s t) ≤ _
  rw [mean₂_mul p (fun s t => ∑ i, E i s t),mean₂_sum p E, energy, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hF := profile_nonneg (μ i) (ν i) (D i) (δ/b)
  have hs := smooth_sum hF
    (scale_finite (hμ i) (hν i) (D i) (div_pos hδ hb) (div_pos hδ hb)) r r
  have he := (mean_envelope h hb hB i hF).trans
    (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*δ^2)).trans_eq (by ring)

include hμ hν in
theorem independent_bound (h : Shuffle p d r b B) (hδ : 0 < δ) (hb : 0 < b) (hB : 0 ≤ B) :
    mean₂ p (fun s t => supremumResponse μ ν D δ (d s) (d t) ^ 2) ≤
      8192 * δ^2 * B^2 * energy μ ν D :=
  (mean₂_mono h.pos (fun s t =>
    supremum_bound D hμ hν hδ hb (h.support s) (h.support t))).trans
      (mean_control D hμ hν h hδ hb hB)

#print axioms mean_control
#print axioms independent_bound
end
end RegularityTowerHeight
