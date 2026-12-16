import Papers.RegularityTowerHeight.Chain
import Papers.RegularityTowerHeight.Conditional
import Papers.RegularityTowerHeight.Independent

/- U4. A finite probabilistic report. The cell index and the random shuffle are
observable. The level and the sampled input vertex are hidden. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]

structure Law (p : X → ℝ) : Prop where
  pos : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

theorem unifLaw (X : Type*) [Fintype X] [Nonempty X] : Law (uniform X) :=
  ⟨uniform_nonneg,uniform_sum⟩

theorem vol_sum (p : X → ℝ) (f : I → X → ℝ) :
    volume p (fun x => ∑ i, f i x) = ∑ i, volume p (f i) := by
  unfold volume
  simp_rw [mul_sum]
  exact sum_comm

theorem vol_comm (p : X → ℝ) (q : Y → ℝ) (f : X → Y → ℝ) :
    volume p (fun x => volume q (f x)) = volume q (fun y => volume p (fun x => f x y)) := by
  unfold volume
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem vol_smul (p f : X → ℝ) (c : ℝ) :
    volume p (fun x => c * f x) = c * volume p f := by
  unfold volume
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem vol_add (p f g : X → ℝ) :
    volume p (fun x => f x + g x) = volume p f + volume p g := by
  simp only [volume,mul_add,sum_add_distrib]

theorem Law.const {p : X → ℝ} (h : Law p) (c : ℝ) :
    volume p (fun _ => c) = c := by rw [volume,← sum_mul,h.total,one_mul]

theorem Law.mono {p f g : X → ℝ} (h : Law p) (hf : ∀ x, f x ≤ g x) :
    volume p f ≤ volume p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x) (h.pos x)

theorem vol_product (p : X → ℝ) (q : Y → ℝ) (f : X × Y → ℝ) :
    volume (tensor p q) f = volume p (fun x => volume q (fun y => f (x,y))) := by
  simp only [volume,tensor,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem Law.prod {p : X → ℝ} {q : Y → ℝ} (h : Law p) (k : Law q) :
    Law (tensor p q) := by
  refine ⟨fun z => mul_nonneg (h.pos z.1) (k.pos z.2),?_⟩
  simp only [tensor,Fintype.sum_prod_type,← mul_sum,k.total,mul_one,h.total]

def blend (d : I → ℝ) (μ : I → X → ℝ) (x : X) := ∑ i, d i * μ i x

theorem Law.blend {d : I → ℝ} {μ : I → X → ℝ} (h : Law d) (k : ∀ i, Law (μ i)) :
    Law (RegularityTowerHeight.blend d μ) := by
  refine ⟨fun x => sum_nonneg fun i _ => mul_nonneg (h.pos i) ((k i).pos x),?_⟩
  unfold RegularityTowerHeight.blend
  rw [sum_comm]
  simp only [← mul_sum, (k _).total, mul_one, h.total]

theorem vol_blend (d : I → ℝ) (μ : I → X → ℝ) (f : X → ℝ) :
    volume (blend d μ) f = ∑ i, d i * volume (μ i) f := by
  simp only [volume,blend,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

variable [DecidableEq X] {L : ℕ}

def ancestors (C : ℕ → Cells X) (x : X) (i : Fin L) := cond (C i) x

def posterior (C : ℕ → Cells X) (d : Fin L → ℝ) (x : X) :=
  blend d (ancestors C x)

theorem condLaw (P : Cells X) (x : X) : Law (cond P x) :=
  ⟨cond_nonneg P x,cond_total P x⟩

theorem posterior_law (C : ℕ → Cells X) {d : Fin L → ℝ} (h : Law d) (x : X) :
    Law (posterior C d x) := h.blend fun _ => condLaw _ _

theorem posterior_code {C : ℕ → Cells X} (hc : ∀ i, Finer (C (i+1)) (C i))
    (d : Fin L → ℝ) {x y : X} (h : label (C (L-1)) x = label (C (L-1)) y) :
    posterior C d x = posterior C d y := by
  have he (i : Fin L) : (C i).part x = (C i).part y :=
    finer_chain hc (by omega : i.val ≤ L-1) (same_label.mp h)
  funext z
  unfold posterior blend
  exact sum_congr rfl fun i _ => by simp only [ancestors,cond,he i]

theorem posterior_marginal (C : ℕ → Cells X) {d : Fin L → ℝ} (h : Law d) (x : X) :
    volume (uniform X) (fun y => posterior C d y x) = uniform X x := by
  unfold posterior blend
  rw [vol_sum _ (fun i y => d i * ancestors C y i x)]
  simp_rw [vol_smul _ (fun y => ancestors C y _ x)]
  simp only [ancestors,volume,cond_mix,← sum_mul,h.total,one_mul]

#print axioms posterior_law
#print axioms posterior_code
#print axioms posterior_marginal
end
end RegularityTowerHeight
