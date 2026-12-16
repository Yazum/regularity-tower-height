import Papers.RegularityTowerHeight.Conditional
import Papers.RegularityTowerHeight.CutTests
import Mathlib.Data.Fintype.Powerset

/- Select a different maximizing signed rectangle in every block pair.
Old labels, rather than particular representatives, index these choices. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def gate (a b : Finset X) (c : ℝ) (z : X × X) :=
  if z.1 ∈ a ∧ z.2 ∈ b then c else 0

def maskedValue (μ ν : X → ℝ) (D : X × X → ℝ) (a b : Finset X) (c : ℝ) :=
  dot (tensor μ ν) D (gate a b c)

theorem masked_eq (μ ν : X → ℝ) (D : X × X → ℝ) (a b : Finset X) (c : ℝ) :
    maskedValue μ ν D a b c =
    (∑ i ∈ a, ∑ j ∈ b, μ i * ν j * D (i,j)) * c := by
  unfold maskedValue dot gate
  simp only [mul_ite,mul_zero,← sum_filter]
  rw [show univ.filter (fun z : X × X => z.1 ∈ a ∧ z.2 ∈ b) = a ×ˢ b by ext; simp,
    sum_product,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun j _ => by unfold tensor; ring

theorem max_rectangle (μ ν : X → ℝ) (D : X × X → ℝ) :
    ∃ (a b : Finset X) (c : ℝ), |c| ≤ 1 ∧ ∀ f g, Bounded f → Bounded g →
      |integral₂ μ ν D f g| ≤ maskedValue μ ν D a b c := by
  let K := fun i j => μ i * ν j * D (i,j)
  let score := fun p : Finset X × Finset X => ∑ i ∈ p.1, ∑ j ∈ p.2, K i j
  obtain ⟨p,_,hp⟩ := exists_max_image univ (fun p => |score p|) univ_nonempty
  refine ⟨p.1,p.2,if 0 ≤ score p then 1 else -1,by split <;> norm_num,?_⟩
  intro f g hf hg
  have he : integral₂ μ ν D f g = rect univ univ K f g := by
    unfold integral₂ dot rect
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by unfold tensor K; ring
  have hopt : maskedValue μ ν D p.1 p.2 (if 0 ≤ score p then 1 else -1) = |score p| := by
    rw [masked_eq]
    change score p * _ = _
    split
    · rw [mul_one, abs_of_nonneg ‹_›]
    · rw [mul_neg_one,abs_of_neg (not_le.mp ‹_›)]
  rw [he,hopt]
  obtain ⟨a,_,b,_,h₁⟩ := extreme_rectangle univ univ K f g (fun i _ => hf i) (fun j _ => hg j)
  obtain ⟨s,_,t,_,h₂⟩ := extreme_rectangle univ univ (fun i j => -K i j) f g
    (fun i _ => hf i) (fun j _ => hg j)
  have hl := abs_le.mp (hp (s,t) (mem_univ _))
  change -|score p| ≤ (∑ i ∈ s, ∑ j ∈ t, K i j) ∧ _ at hl
  simp only [rect,mul_neg,sum_neg_distrib] at h₂
  exact abs_le.mpr ⟨hl.1.trans (neg_le_neg_iff.mp h₂),
    h₁.trans (abs_le.mp (hp (a,b) (mem_univ _))).2⟩

theorem LocalCut.majorant {P Q : Cells X} {D : X × X → ℝ} {ξ : ℝ}
    (h : LocalCut P Q D ξ) :
    ∃ M : X × X → ℝ, volume (uniform (X × X)) M ≤ ξ ∧
      ∀ x y f g, Bounded f → Bounded g →
        |integral₂ (cond P x) (cond Q y) D f g| ≤ M (x,y) := by
  choose u hu using label_surj P
  choose v hv using label_surj Q
  choose a b c hc hmax using fun (i : P.parts) (j : Q.parts) =>
    max_rectangle (cond P (u i)) (cond Q (v j)) D
  let w : Witness P Q := ⟨fun i j x => decide (x ∈ a i j), fun i j y => decide (y ∈ b i j),
    c,hc⟩
  refine ⟨project (blocks P Q) (fun z => D z * w.read z),?_,?_⟩
  · rw [mean_project]
    exact h w
  intro x y f g hf hg
  have h₁ : cond P (u (label P x)) = cond P x := by
    funext t
    simp only [cond,same_label.mp (hu (label P x))]
  have h₂ : cond Q (v (label Q y)) = cond Q y := by
    funext t
    simp only [cond,same_label.mp (hv (label Q y))]
  have ht := hmax (label P x) (label Q y) f g hf hg
  rw [h₁,h₂] at ht
  refine ht.trans_eq ?_
  rw [project_pair_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases hzx : z.1 ∈ P.part x
  · by_cases hzy : z.2 ∈ Q.part y
    · have hx := same_label.mpr ((P.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).mp hzx)
      have hy := same_label.mpr ((Q.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).mp hzy)
      simp [w,Witness.read,hx,hy,gate]
    · simp [tensor,cond,hzy]
  · simp [tensor,cond,hzx]

#print axioms max_rectangle
#print axioms LocalCut.majorant
end
end RegularityTowerHeight
