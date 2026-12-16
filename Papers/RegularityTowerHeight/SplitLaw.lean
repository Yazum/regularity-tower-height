import Papers.RegularityTowerHeight.Reports
import Papers.RegularityTowerHeight.Replicas

/- §§3–5. Conditional finite type laws accommodate partitions on arbitrary auxiliary spaces. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {A B X Y J : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [Fintype J] {μ : A → ℝ} {ν : B → ℝ}

/-- Class weights and distributions of the finite types conditional on
a class. A class of mass zero can use any conditional law. -/
structure SplitLaw {A : Type*} [Fintype A] (μ : A → ℝ) where
  Label : Type
  [fin : Fintype Label]
  weight : Label → ℝ
  post : Label → A → ℝ
  prior : Law weight
  conditional : ∀ i, Law (post i)
  marginal : ∀ a, volume weight (fun i => post i a) = μ a

attribute [instance] SplitLaw.fin

def SplitLaw.count (P : SplitLaw μ) := Fintype.card P.Label

def SplitLaw.cost (P : SplitLaw μ) (Q : SplitLaw ν) (W : A × B → ℝ) (u v ε : ℝ) :=
  expense W u v ε P.weight Q.weight P.post Q.post

theorem SplitLaw.average (P : SplitLaw μ) (f : A → ℝ) :
    volume P.weight (fun i => volume (P.post i) f) = volume μ f := by
  unfold volume
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul]
  exact congrArg (· * f a) (P.marginal a)

theorem SplitLaw.base (P : SplitLaw μ) : Law μ := by
  refine ⟨fun a => (show 0 ≤ volume P.weight (fun i => P.post i a) from
    sum_nonneg fun i _ => mul_nonneg (P.prior.pos _) ((P.conditional i).pos a)).trans_eq
      (P.marginal a),?_⟩
  have h := (P.average (fun _ => 1)).symm
  simp_rw [(P.conditional _).const,P.prior.const] at h
  simpa only [volume,mul_one] using h

def SplitLaw.image (P : SplitLaw μ) (f : A → B) : SplitLaw (imageMass μ f) where
  Label := P.Label
  weight := P.weight
  post := fun i => imageMass (P.post i) f
  prior := P.prior
  conditional := fun i => (P.conditional i).image f
  marginal := by
    intro b
    have h := P.average (fun a => if f a = b then 1 else 0)
    simpa only [volume,imageMass,mul_ite,mul_one,mul_zero] using h

theorem volume_image₂ (p : X → ℝ) (q : Y → ℝ)
    (f : X → A) (g : Y → B) (W : A × B → ℝ) :
    volume (tensor (imageMass p f) (imageMass q g)) W =
      volume (tensor p q) (fun z => W (f z.1,g z.2)) := by
  rw [vol_product,vol_product]
  simp_rw [vol_image]

theorem HasLaw.image_unif {n : ℕ} {f : Fin n → A} (h : HasLaw μ f)
    (hn : 0 < n) : imageMass (uniform (Fin n)) f = μ := by
  classical
  funext a
  have he := h.fiber hn a
  simpa only [imageMass,uniform,Fintype.card_fin,← sum_filter,sum_const,nsmul_eq_mul,
    ← div_eq_mul_inv,mass] using he

#print axioms SplitLaw.average
#print axioms SplitLaw.base
#print axioms volume_image₂
#print axioms HasLaw.image_unif
end
end RegularityTowerHeight
