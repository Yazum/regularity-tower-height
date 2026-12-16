import Papers.RegularityTowerHeight.DataSpace
import Papers.RegularityTowerHeight.SignedStudy

/- v2 §3.2. Realize every level and site sign on the same finite uniform product. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
abbrev Coins (s : ℕ) (J : Type*) := J × Fin s → Bool
abbrev SignSpace (s ℓ : ℕ) (J Z : Type*) := DataSpace s ℓ (Coins s J) Z

variable {s ℓ : ℕ} {J Z : Type*} (j : J)

def readSign (j : J) (t : Fin s) (y : SignSpace s ℓ J Z) :=
  if y.1.2.2.2 (j,t) then (1:ℝ) else -1

def flipSign (j : J) (t : Fin s) (y : SignSpace s ℓ J Z) : SignSpace s ℓ J Z :=
  ((y.1.1,y.1.2.1,y.1.2.2.1,fun p => if p = (j,t) then !(y.1.2.2.2 p) else y.1.2.2.2 p),y.2)

theorem read_range (t : Fin s) (y : SignSpace s ℓ J Z) :
    readSign j t y = 1 ∨ readSign j t y = -1 := by unfold readSign;split <;> simp

theorem int_flip (t : Fin s) : Function.Involutive (flipSign (ℓ := ℓ) (Z := Z) j t) := by
  rintro ⟨⟨a,b,c,k⟩,z⟩
  simp only [flipSign,Prod.mk.injEq,true_and,and_true]
  funext p
  by_cases h : p = (j,t) <;> simp [h]

theorem read_own (t z : Fin s) (y : SignSpace s ℓ J Z) :
    readSign j z (flipSign j t y) = siteSign t z * readSign j z y := by
  by_cases h : t = z
  · subst t
    cases hk : y.1.2.2.2 (j,z) <;> norm_num [readSign,siteSign,flipSign,hk]
  simp [readSign,siteSign,flipSign,h,Ne.symm h]

theorem read_other {j k : J} (hne : j ≠ k) (t z : Fin s) (y : SignSpace s ℓ J Z) :
    readSign k z (flipSign j t y) = readSign k z y := by
  simp [readSign,flipSign,hne.symm]

variable [Fintype J] [Fintype Z] [DecidableEq J]
    (P : SplitLaw (uniform (SignSpace s ℓ J Z))) (g : P.Label → Fin s) (ι : ℝ)

def dataFlips : SignFlips (DataSpace.predict P g ι) where
  flip := fun t => (int_flip j t).toPerm
  twice := int_flip j
  commute := by
    rintro i t ⟨⟨a,b,c,k⟩,z⟩
    change flipSign j i (flipSign j t _) = flipSign j t (flipSign j i _)
    simp only [flipSign,Prod.mk.injEq,true_and,and_true]
    funext p
    split_ifs <;> rfl
  weight := by intros;rfl
  site := by intros;rfl
end V2

#print axioms V2.int_flip
#print axioms V2.read_own
#print axioms V2.read_other
#print axioms V2.dataFlips
end
end RegularityTowerHeight
