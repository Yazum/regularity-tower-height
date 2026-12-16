import Papers.RegularityTowerHeight.DetectsLevel
import Papers.RegularityTowerHeight.TwoCopies
import Papers.RegularityTowerHeight.DataFlips
import Papers.RegularityTowerHeight.LabelGrowth

/- v2 §§3.2–3.5. Label coordinates, independent sign coordinates and the reset tables chosen before the partition. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
abbrev Alphabet (θ : ℝ) (i : ℕ) := Fin (widths θ i)
abbrev Tape (θ : ℝ) (H : ℕ) := ∀ i : Fin (H+1), Alphabet θ i.val
abbrev World (θ : ℝ) (H ℓ : ℕ) (J : Type) :=
  SignSpace (siteCount θ) ℓ J (Tape θ H)

variable {θ a b ε : ℝ} {H ℓ : ℕ} {J : Type}

def label (i : Fin (H+1)) (x : World θ H ℓ J) := x.2 i
def pulse (a : ℝ) := 10^4*a/(1/1000)

abbrev ResetTable (θ : ℝ) (i : ℕ) :=
  Tables (Alphabet θ (i+1)) (Alphabet θ i) Unit (Alphabet θ i)

abbrev ResetFamily (θ : ℝ) (H : ℕ) := ∀ i : Fin H, ResetTable θ i.val

def IsReset (a : ℝ) (D : ResetFamily θ H) :=
  ∀ i, GoodTables (fun _ => ()) id (D i) 1 (pulse a) 1 (θ^80)

theorem choose_resets (ht : Small θ) (ha : θ ≤ a) (ha' : 10^4*a ≤ 1/10^6) (H : ℕ) :
    ∃ D : ResetFamily θ H, IsReset a D := by
  have hp : 0 ≤ pulse a := by unfold pulse;linarith only [ht.pos,ha]
  have hp' : pulse a ≤ 1 := by unfold pulse;linarith only [ha']
  have h (i : Fin H) : ∃ D : ResetTable θ i.val,
      GoodTables (fun _ => ()) id D 1 (pulse a) 1 (θ^80) := by
    obtain ⟨T,hT⟩ := reset_tables ht (ht.width i.val) (N := widths θ (i.val+1)) rfl hp hp'
    exact ⟨⟨fun _ => true,T,fun _ => true⟩,hT⟩
  choose D hD using h
  exact ⟨D,hD⟩

variable [∀ i, NeZero (widths θ i)]

def resetLevel (J : Type) (ℓ : ℕ) (D : ResetFamily θ H) (i : Fin H) :
    Pattern (World θ H ℓ J) (World θ H ℓ J) :=
  resetPattern (label i.succ) (label i.castSucc) (D i)

theorem reset_good (D : ResetFamily θ H) (h : IsReset a D) (i : Fin H) :
    (resetLevel J ℓ D i).good 1 (pulse a) 1 (θ^80) := by
  unfold Pattern.good
  rw [one_pow]
  exact h i
end V2

#print axioms V2.choose_resets
#print axioms V2.reset_good
end
end RegularityTowerHeight
