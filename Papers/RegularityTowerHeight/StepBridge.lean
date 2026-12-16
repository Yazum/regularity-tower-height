import Papers.RegularityTowerHeight.Weak
import Papers.RegularityTowerHeight.Coupling

/- U5. Compare only the projected kernel across reassignments. Before and
after that comparison the actual kernel pays a separate cut error. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X : Type*} [Fintype X] {W V : X × X → ℝ}
  {x y a b : X → ℝ} {ζ c m : ℝ}

theorem Weak.scaled (h : Weak W V ζ) (c : ℝ)
    (hx : ∀ t, 0 ≤ x t ∧ x t ≤ m * uniform X t)
    (hy : ∀ t, 0 ≤ y t ∧ y t ≤ m * uniform X t) :
    |volume (tensor x y) (fun z => W z - c) - volume (tensor x y) (fun z => V z - c)| ≤
      m^2 * ζ := by
  obtain ⟨f,hf,he⟩ := sub_test hx
  obtain ⟨g,hg,hg'⟩ := sub_test hy
  have hh := h f g hf hg
  have ht : volume (tensor x y) (fun z => W z - c) - volume (tensor x y) (fun z => V z - c) =
      m^2 * integral₂ (uniform X) (uniform X) (fun z => W z - V z) f g := by
    unfold volume integral₂ dot
    rw [← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    unfold tensor
    rw [← he,← hg']
    ring
  rw [ht,abs_mul,abs_of_nonneg (sq_nonneg m)]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem total_product (x y : X → ℝ) :
    ∑ z, tensor x y z = (∑ i, x i) * ∑ j, y j := by
  simp only [tensor,Fintype.sum_prod_type,← mul_sum,← sum_mul]

theorem bounded_gap {F w w' : X → ℝ} (h : ∀ x, w' x ≤ w x) (hf : ∀ x, |F x| ≤ 1) :
    |volume w F - volume w' F| ≤ (∑ x, w x) - ∑ x, w' x := by
  unfold volume
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (h _))]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (h _)) (hf _)

variable [DecidableEq X] {H : Cells X}

theorem step_gap (hc : constantOn (blocks H H) V) (hv : ∀ z, |V z| ≤ 1)
    (hx : ∀ t, 0 ≤ x t) (hb : ∀ t, 0 ≤ b t) (ha : Dominated H a x)
    (hd : Dominated H b y) :
    |volume (tensor x y) V - volume (tensor a b) V| ≤
      ((∑ t, x t) * ∑ t, y t) - ((∑ t, a t) * ∑ t, b t) := by
  choose rep hr using label_surj H
  have h (z : H.parts × H.parts) :
      tensor (localMass H a) (localMass H b) z ≤ tensor (localMass H x) (localMass H y) z :=
    mul_le_mul (ha z.1) (hd z.2) (sum_nonneg fun t _ => hb t) (sum_nonneg fun t _ => hx t)
  rw [local_tensor H x y V hc rep hr,local_tensor H a b V hc rep hr]
  exact (bounded_gap h (F := fun z => V (rep z.1,rep z.2)) (fun _ => hv _)).trans_eq
    (by rw [total_product,total_product,sum_local,sum_local,sum_local,sum_local])

theorem bridge (hw : Weak W V ζ) (hc : constantOn (blocks H H) V) (hv : Bounded V)
    (h0 : 0 ≤ c ∧ c ≤ 1)
    (hx : ∀ t, 0 ≤ x t ∧ x t ≤ m * uniform X t)
    (hy : ∀ t, 0 ≤ y t ∧ y t ≤ m * uniform X t)
    (ha : ∀ t, 0 ≤ a t ∧ a t ≤ m * uniform X t)
    (hb : ∀ t, 0 ≤ b t ∧ b t ≤ m * uniform X t)
    (hax : Dominated H a x) (hby : Dominated H b y) :
    |volume (tensor x y) (fun z => W z - c)| ≤
      |volume (tensor a b) (fun z => W z - c)| + 2 * m^2 * ζ +
      ((∑ t, x t) * ∑ t, y t) - ((∑ t, a t) * ∑ t, b t) := by
  have hp : constantOn (blocks H H) (fun z => V z - c) :=
    fun _ _ h => congrArg (fun t => t - c) (hc h)
  have hh (z) : |V z - c| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hv z,h0],by linarith only [hv z,h0]⟩
  have h1 := (abs_sub_abs_le_abs_sub _ _).trans (hw.scaled c hx hy)
  have h2 := (abs_sub_abs_le_abs_sub _ _).trans
    (step_gap hp hh (fun t => (hx t).1) (fun t => (hb t).1) hax hby)
  have h4 := (abs_sub_abs_le_abs_sub _ _).trans
    ((abs_sub_comm _ _).trans_le (hw.scaled c ha hb))
  linarith only [h1,h2,h4]

#print axioms Weak.scaled
#print axioms step_gap
#print axioms bridge
end
end RegularityTowerHeight
