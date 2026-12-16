import Papers.RegularityTowerHeight.Cells
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.EquivFin

/- U5. Simultaneous integer quotas. Embed each required slot twice, once
on each side, then extend the matching of these embeddings to a permutation. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X I J : Type*} [Fintype I] [Fintype J]

abbrev Places (a : I → J → ℕ) := (i : I) × (j : J) × Fin (a i j)

omit [Fintype I] in
theorem pack (A : I → Finset X) (a : I → J → ℕ)
    (hd : ∀ i i' x, x ∈ A i → x ∈ A i' → i = i')
    (hc : ∀ i, ∑ j, a i j ≤ (A i).card) :
    ∃ f : Places a → X, Function.Injective f ∧ ∀ u, f u ∈ A u.1 := by
  have h (i : I) : Nonempty (((j : J) × Fin (a i j)) ↪ A i) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_sigma] using hc i)
  let g := fun i => Classical.choice (h i)
  refine ⟨fun u => (g u.1 u.2).val,?_,fun u => (g u.1 u.2).property⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  change (g i u).val = (g j v).val at he
  have hij := hd i j _ (g i u).property (by rw [he];exact (g j v).property)
  subst j
  rw [(g i).injective (Subtype.ext he)]

def flipPlaces (a : I → J → ℕ) : Places a ≃ Places (fun j i => a i j) where
  toFun u := ⟨u.2.1,u.1,u.2.2⟩
  invFun u := ⟨u.2.1,u.1,u.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [DecidableEq X]

theorem place (A : I → Finset X) (B : J → Finset X) (a : I → J → ℕ)
    (ha : ∀ i i' x, x ∈ A i → x ∈ A i' → i = i')
    (hb : ∀ j j' x, x ∈ B j → x ∈ B j' → j = j')
    (hc : ∀ i, ∑ j, a i j ≤ (A i).card)
    (hd : ∀ j, ∑ i, a i j ≤ (B j).card) :
    ∃ σ : Equiv.Perm X, ∀ i j, a i j ≤ (A i ∩ (B j).map σ.toEmbedding).card := by
  obtain ⟨f,hf,fa⟩ := pack A a ha hc
  obtain ⟨g,hg,gb⟩ := pack B (fun j i => a i j) hb hd
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (g ∘ flipPlaces a) f
    (hg.comp (flipPlaces a).injective) hf
  refine ⟨σ,fun i j => ?_⟩
  have hm (k : Fin (a i j)) : f ⟨i,j,k⟩ ∈ A i ∩ (B j).map σ.toEmbedding :=
    mem_inter.mpr ⟨fa _,mem_map.mpr
      ⟨g ⟨j,i,k⟩,gb _,hσ ⟨i,j,k⟩⟩⟩
  let b := fun k : Fin (a i j) =>
    (⟨f ⟨i,j,k⟩,hm k⟩ : ↥(A i ∩ (B j).map σ.toEmbedding))
  have hi : Function.Injective b := by
    intro k l e
    have he : (⟨i,j,k⟩ : Places a) = ⟨i,j,l⟩ := hf (congrArg Subtype.val e)
    simpa using he
  simpa using Fintype.card_le_of_injective b hi

#print axioms pack
#print axioms place
end
end RegularityTowerHeight
