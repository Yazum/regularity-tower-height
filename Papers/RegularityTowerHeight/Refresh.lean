import Papers.RegularityTowerHeight.NoEscape

/- §§3.5 and 4. Uniform auxiliary data, independent coordinates and resampling by an involution. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
open Function

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

theorem uniform_counts (X : Type*) [Fintype X] [Nonempty X] :
    Counts (uniform X) (Fintype.card X) := by
  have h : (Fintype.card X:ℝ) ≠ 0 := by positivity
  exact ⟨fun _ => 1,by simp,fun _ => by simp [uniform,h]⟩

theorem uniform_prod (f : X × Y → ℝ) :
    volume (uniform (X × Y)) f =
      volume (uniform X) (fun x => volume (uniform Y) (fun y => f (x,y))) := by
  rw [show uniform (X × Y) = tensor (uniform X) (uniform Y) from funext uniform_product,
    vol_product]

theorem uniform_reindex {r : X → X} (h : Involutive r) (f : X → ℝ) :
    volume (uniform X) (fun x => f (r x)) = volume (uniform X) f := by
  simp only [volume,uniform,← mul_sum]
  exact congrArg (_ * ·) (Equiv.sum_comp (show X ≃ X from ⟨r,r,h,h⟩) f)

theorem uniform_preserves {r : X → X} {N : X → Prop} (h : Involutive r)
    (hn : ∀ x, N (r x) ↔ N x) : PreservesOn (uniform X) N r := by
  intro U
  simpa only [event,hn] using uniform_reindex h (fun x => flag (N x ∧ U x))

variable {A : I → Type*} [∀ i, Fintype (A i)] [DecidableEq I]

abbrev Sample (X : Type*) {I : Type*} (A : I → Type*) := X × (∀ i, A i)

def replaceAt (x : Sample X A) (i : I) (v : A i) : Sample X A :=
  (x.1,update x.2 i v)

theorem refresh (i : I) [Nonempty (A i)] (f : Sample X A → ℝ) :
    volume (uniform (Sample X A)) f =
      volume (uniform (Sample X A)) (fun x =>
        volume (uniform (A i)) (fun v => f (replaceAt x i v))) := by
  let r : Sample X A × A i → Sample X A × A i :=
    fun z => (replaceAt z.1 i z.2,z.1.2 i)
  have hr : Involutive r := by
    rintro ⟨⟨a,x⟩,v⟩
    simp [r,replaceAt,update_idem]
  have hu := uniform_reindex hr (fun z => f z.1)
  rw [uniform_prod (Y := A i),uniform_prod (Y := A i) (fun z : Sample X A × A i => f z.1)] at hu
  simp only [(unifLaw (A i)).const] at hu
  exact hu.symm

theorem independent_at (i : I) [Nonempty (A i)] (g : Sample X A → ℝ) (f : A i → ℝ)
    (hg : ∀ x v, g (replaceAt x i v) = g x) :
    volume (uniform (Sample X A)) (fun x => g x * f (x.2 i)) =
      volume (uniform (Sample X A)) g * volume (uniform (A i)) f := by
  rw [refresh i]
  simp only [hg]
  simp only [replaceAt,update_self,vol_smul]
  simp only [volume,← mul_assoc,← sum_mul]

#print axioms uniform_counts
#print axioms uniform_preserves
#print axioms refresh
#print axioms independent_at
end
end RegularityTowerHeight
