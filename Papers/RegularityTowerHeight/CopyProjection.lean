import Papers.RegularityTowerHeight.EntryChange

/- v2 Lemma 3.1. Restrict either coupling to a coincidence pattern, then project to old labels. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {μ : X × X → ℝ} {ν : Y × Y → ℝ}

def UniformMap (f : X → A) :=
  ∀ g : A → ℝ, volume (uniform X) (fun x => g (f x)) = volume (uniform A) g

theorem uniform_id : UniformMap (id : X → X) := fun _ => rfl

theorem uniform_fst [Nonempty Y] : UniformMap (Prod.fst : X × Y → X) := by
  intro g
  rw [uniform_prod]
  simp only [(unifLaw Y).const]

theorem UniformMap.read {f : X → A} {g : Y → B} (hf : UniformMap f) (hg : UniformMap g) :
    BalancedRead (fun z : X × Y => (f z.1,g z.2)) := by
  intro i
  rw [event,uniform_prod]
  have he (x : X) : volume (uniform Y) (fun y => flag ((f x,g y) = i)) =
      volume (uniform B) (fun b => flag ((f x,b) = i)) := hg (fun b => flag ((f x,b) = i))
  simp_rw [he]
  rw [hf (fun a => volume (uniform B) (fun b => flag ((a,b) = i))),
    ← uniform_prod (fun z => flag (z = i))]
  simp [volume,uniform,flag]

theorem probe_iff {w : X × X → ℝ} :
    Subcoupling w ↔ (∀ z, 0 ≤ w z) ∧
    ∀ (b : Bool) (f : X → ℝ), (∀ x, 0 ≤ f x) →
      volume w (fun z => f (pick b z)) ≤ volume (uniform X) f := by
  refine ⟨fun h => ⟨h.pos,h.probe⟩,fun h => ⟨h.1,?_,?_⟩⟩
  · intro i
    have hu := h.2 false (fun x => flag (x = i)) (fun _ => (flag_bounds _).1)
    rw [volume,Fintype.sum_prod_type,sum_comm] at hu
    simpa [volume,pick,flag,uniform] using hu
  intro j
  have hu := h.2 true (fun x => flag (x = j)) (fun _ => (flag_bounds _).1)
  simpa [volume,Fintype.sum_prod_type,pick,flag,uniform] using hu

def bothMap (f : X → A) (z : X × X) := (f z.1,f z.2)

def restrictedImage (μ : X × X → ℝ) (f : X → A) (E : X × X → Prop) :=
  imageMass (fun z => μ z * flag (E z)) (bothMap f)

theorem Subcoupling.restrict (h : Subcoupling μ) {f : X → A} (hf : UniformMap f)
    (E : X × X → Prop) : Subcoupling (restrictedImage μ f E) := by
  rw [probe_iff]
  unfold restrictedImage
  refine ⟨fun z => sum_nonneg fun x _ => ?_,fun b g hg => ?_⟩
  · split
    · exact mul_nonneg (h.pos _) (flag_bounds _).1
    exact le_rfl
  rw [vol_image,← hf g]
  refine le_trans ?_ (h.probe b (fun x => g (f x)) (fun _ => hg _))
  refine sum_le_sum fun z _ => ?_
  have he : pick b (bothMap f z) = f (pick b z) := by cases b <;> rfl
  dsimp only
  rw [he]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (h.pos _) (flag_bounds _).2) (hg _)
end V2

#print axioms V2.UniformMap.read
#print axioms V2.probe_iff
#print axioms V2.Subcoupling.restrict
end
end RegularityTowerHeight
