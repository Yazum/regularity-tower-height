import Papers.RegularityTowerHeight.Posterior

/- U4. Apply U2 at fixed reports before averaging the two representatives. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {Ω X : Type*} [Fintype Ω] [Fintype X]
    {L r : ℕ} {p : Ω → ℝ} {d : Ω → Fin L → ℝ} {δ b B : ℝ}

theorem Shuffle.law (h : Shuffle p d r b B) : Law p := ⟨h.pos,h.prob⟩
theorem Shuffle.slots (h : Shuffle p d r b B) (hb : 0 < b) (s : Ω) : Law (d s) :=
  ⟨fun i => (h.support s i).nonneg hb,h.total s⟩

theorem mean₂_as_volume (p : Ω → ℝ) (F : Ω → Ω → ℝ) :
    mean₂ p F = volume (tensor p p) (fun z => F z.1 z.2) := by
  rw [vol_product]
  rfl

theorem mean₂_swap (p : Ω → ℝ) (F : Ω → Ω → ℝ) :
    mean₂ p (fun s t => F t s) = mean₂ p F := (vol_comm p p F).symm

theorem mean₂_vol (p : Ω → ℝ) (q : X → ℝ) (F : Ω → Ω → X → ℝ) :
    mean₂ p (fun s t => volume q (F s t)) =
      volume q (fun x => mean₂ p (fun s t => F s t x)) := by
  simp_rw [mean₂_as_volume]
  exact vol_comm (tensor p p) q (fun z => F z.1 z.2)

theorem mean₂_const (h : Law p) (a : ℝ) :
    mean₂ p (fun _ _ => a) = a := by
  rw [mean₂_as_volume,(h.prod h).const]

theorem vol_swap (f : X × X → ℝ) :
    volume (uniform (X × X)) (fun z => f z.swap) = volume (uniform (X × X)) f := by
  exact Equiv.sum_comp (Equiv.prodComm X X) (fun z => uniform (X × X) z * f z)

variable [DecidableEq X] {C : ℕ → Cells X} (W : X × X → ℝ)

def diagonalCost (C : ℕ → Cells X) (W : X × X → ℝ) (δ b : ℝ) (r : ℕ)
    (s t : Fin L → ℝ) (z : X × X) :=
  control (ancestors C z.1) (ancestors C z.2) (fun i => increment C W i)
    δ b r s t

theorem mean_energy (C : ℕ → Cells X) (F : Fin L → X × X → ℝ) :
    volume (uniform (X × X)) (fun z => energy (ancestors C z.1) (ancestors C z.2) F) =
      ∑ i, squareAvg (F i) := by
  have he (z : X × X) : energy (ancestors C z.1) (ancestors C z.2) F =
      ∑ i : Fin L, project (full C i) (fun w => F i w * F i w) z :=
    sum_congr rfl fun i _ => (project_pair_sum (C i) (C i) z (fun w => F i w * F i w)).symm
  simp_rw [he]
  rw [vol_sum _ (fun i : Fin L => project (full C i) (fun w => F i w * F i w))]
  exact sum_congr rfl fun _ _ => mean_project _ _

theorem diagonal_mean [Nonempty X] (hc : ∀ i, Finer (C (i+1)) (C i))
    (h : Shuffle p d r b B) (hδ : 0 < δ) (hb : 0 < b) (hB : 0 ≤ B) :
    mean₂ p (fun s t => volume (uniform (X × X)) (diagonalCost C W δ b r (d s) (d t))) ≤
      8192 * δ^2 * B^2 * deltaE C W L := by
  let F := fun i : Fin L => increment C W i
  let E := fun z : X × X => energy (ancestors C z.1) (ancestors C z.2) F
  rw [mean₂_vol p _ (fun s t => diagonalCost C W δ b r (d s) (d t))]
  refine le_trans ((unifLaw (X × X)).mono (g := fun z => 8192 * δ^2 * B^2 * E z)
    (fun z => mean_control F (fun i => cond_nonneg _ _) (fun i => cond_nonneg _ _)
      h hδ hb hB)) ?_
  rw [vol_smul _ E]
  unfold E
  rw [mean_energy]
  exact mul_le_mul_of_nonneg_left (increments_sq hc W L) (by positivity)

theorem diagonal_sq (h : Shuffle p d r b B) (hδ : 0 < δ) (hb : 0 < b) (s t : Ω)
    (z : X × X) {f g : X → ℝ} (hf : Bounded f) (hg : Bounded g)
    (hm : volume (posterior C (d s) z.1) f ≤ δ)
    (hn : volume (posterior C (d t) z.2) g ≤ δ) :
    (∑ i : Fin L, d s i * d t i * |integral₂ (cond (C i) z.1) (cond (C i) z.2)
      (increment C W i) f g|)^2 ≤ diagonalCost C W δ b r (d s) (d t) z := by
  rw [posterior,vol_blend] at hm hn
  exact response_sq (μ := ancestors C z.1) (ν := ancestors C z.2)
    (fun i => increment C W i) (fun _ => cond_nonneg _ _) (fun _ => cond_nonneg _ _)
    hδ hb (h.support s) (h.support t) (f := fun _ => f) (g := fun _ => g)
    ⟨fun _ => hf,hm⟩ ⟨fun _ => hg,hn⟩

#print axioms mean_energy
#print axioms diagonal_mean
#print axioms diagonal_sq
end
end RegularityTowerHeight
