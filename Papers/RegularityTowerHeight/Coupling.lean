import Papers.RegularityTowerHeight.Allocation

/- U5. Clip the tested submeasure in each weak cell and lift its cell masses
to a submeasure of the old law. No recoupling of the original kernel is used. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] (H : Cells X)

theorem label_in (i : H.parts) {x : X} (hx : x ∈ i.val) : label H x = i :=
  Subtype.ext (H.part_eq_of_mem i.property hx)

theorem lift_local {μ : X → ℝ} {a : H.parts → ℝ} (hp : ∀ x, 0 ≤ μ x)
    (h : ∀ i, 0 ≤ a i ∧ a i ≤ localMass H μ i) :
    ∃ x : X → ℝ, (∀ t, 0 ≤ x t ∧ x t ≤ μ t) ∧ localMass H x = a := by
  obtain ⟨f,hf,he⟩ := sub_test h
  refine ⟨fun t => μ t * f (label H t),fun t =>
    ⟨mul_nonneg (hp t) (hf _).1,mul_le_of_le_one_right (hp t) (hf _).2⟩,?_⟩
  funext i
  rw [← he i,localMass,localMass,sum_mul]
  exact sum_congr rfl fun x hx => by rw [label_in H i hx]

def Dominated (x y : X → ℝ) := ∀ i, localMass H x i ≤ localMass H y i

theorem Dominated.sum_le {H : Cells X} {x y : X → ℝ} (h : Dominated H x y) :
    ∑ t, x t ≤ ∑ t, y t := by
  rw [← sum_local H x,← sum_local H y]
  exact sum_le_sum fun i _ => h i

def Matches (μ a : X → ℝ) (τ : ℝ) :=
  ∀ x, (∀ t, 0 ≤ x t ∧ x t ≤ a t) →
    ∃ y, (∀ t, 0 ≤ y t ∧ y t ≤ μ t) ∧ Dominated H y x ∧ (∑ t, x t) ≤ (∑ t, y t) + τ

theorem match_quota {μ a : X → ℝ} {θ : ℝ} (hp : Law μ) (hθ : 0 ≤ θ)
    (ht : (∑ t, a t) ≤ 1 + θ)
    (hq : ∀ i, localMass H μ i ≤ localMass H a i + θ) :
    Matches H μ a ((H.parts.card+1 : ℝ)*θ) := by
  intro x hx
  let b := fun i => min (localMass H x i) (localMass H μ i)
  have h (i) : 0 ≤ b i ∧ b i ≤ localMass H μ i :=
    ⟨le_min (sum_nonneg fun t _ => (hx t).1) (sum_nonneg fun t _ => hp.pos t),
      min_le_right _ _⟩
  obtain ⟨y,hy,hb⟩ := lift_local H hp.pos h
  refine ⟨y,hy,fun i => by rw [hb]; exact min_le_left _ _,?_⟩
  have he (i : H.parts) : localMass H x i - localMass H y i ≤
      localMass H a i - localMass H μ i + θ := by
    have hl : localMass H x i ≤ localMass H a i :=
      sum_le_sum fun t _ => (hx t).2
    rw [hb]
    unfold b
    rcases le_total (localMass H x i) (localMass H μ i) with hu | hu
    · rw [min_eq_left hu]; linarith only [hq i]
    · rw [min_eq_right hu]; linarith only [hl,hθ]
  have hs := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_coe,nsmul_eq_mul,sum_local,sum_local,sum_local,sum_local,hp.total] at hs
  linarith only [ht,hs]

theorem local_eval (x F : X → ℝ) (hF : constantOn H F) (rep : H.parts → X)
    (hr : ∀ i, label H (rep i) = i) :
    volume x F = ∑ i, localMass H x i * F (rep i) := by
  rw [volume,← sum_local H]
  refine sum_congr rfl fun i _ => ?_
  unfold localMass
  rw [sum_mul]
  refine sum_congr rfl fun t ht => ?_
  exact congrArg (fun w => x t * w) (hF (same_label.mp ((label_in H i ht).trans (hr i).symm)))

theorem local_tensor (x y : X → ℝ) (V : X × X → ℝ)
    (hv : constantOn (blocks H H) V) (rep : H.parts → X) (hr : ∀ i, label H (rep i) = i) :
    volume (tensor x y) V =
    volume (tensor (localMass H x) (localMass H y)) (fun z => V (rep z.1,rep z.2)) := by
  rw [vol_product,vol_product,local_eval H x _ _ rep hr]
  · refine sum_congr rfl fun i _ => ?_
    apply congrArg (fun a => localMass H x i * a)
    exact local_eval H y (fun t => V (rep i,t)) (fun _ _ e =>
      hv ((blocks_eq _ _ _ _).mpr ⟨rfl,e⟩)) rep hr
  · intro s t e
    exact congrArg (volume y) (funext fun j => hv ((blocks_eq _ _ (s,j) (t,j)).mpr ⟨e,rfl⟩))

#print axioms lift_local
#print axioms match_quota
#print axioms local_tensor
end
end RegularityTowerHeight
