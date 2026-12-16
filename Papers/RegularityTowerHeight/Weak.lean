import Papers.RegularityTowerHeight.LocalCut
import Papers.RegularityTowerHeight.Rooms
import Papers.RegularityTowerHeight.Refinement
import Papers.RegularityTowerHeight.TowerCost

/- U5. Specialise U3 to one old part for a uniform fractional cut
approximation. Symmetry is unnecessary for this step. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def Weak (W V : X × X → ℝ) (ζ : ℝ) :=
  ∀ f g, Bounded f → Bounded g →
    |integral₂ (uniform X) (uniform X) (fun z => W z - V z) f g| ≤ ζ

def trivialCells (X : Type*) [Fintype X] [DecidableEq X] : Cells X :=
  splitBy fun _ => ()

theorem trivial_cond (x : X) : cond (trivialCells X) x = uniform X := by
  have h : (trivialCells X).part x = univ := by ext y; simp [trivialCells,split_mem]
  funext y
  simp [cond,h,uniform]

theorem weak_approx [Nonempty X] {W : X × X → ℝ} (hw : Bounded W)
    {ζ : ℝ} (hζ : 0 < ζ) {h : ℕ} (hh : 5 ≤ tower h)
    (hb : bins ζ ≤ tower h) (hs : steps ζ ≤ tower h) :
    ∃ H : Cells X, H.parts.card ≤ tower (h+3) ∧ Bounded (step H H W) ∧
      Weak W (step H H W) ζ := by
  have hc : (trivialCells X).parts.card ≤ 1 :=
    (split_size (fun _ : X => ())).trans (by simp)
  obtain ⟨H,hn,hr⟩ := U3 (trivialCells X) (W := W) hw hζ
  refine ⟨H,hn.trans (next_tower (hc.trans (by omega)) hb hs hh),
    project_bounds _ W hw,?_⟩
  obtain ⟨M,hm,ht⟩ := hr.2.2.1.majorant
  intro f g hf hg
  have hle (z : X × X) :
      |integral₂ (uniform X) (uniform X) (fun w => W w - step H H W w) f g| ≤ M z := by
    simpa only [trivial_cond] using ht z.1 z.2 f g hf hg
  exact ((unifLaw _).const _).symm.trans_le (((unifLaw _).mono hle).trans hm)

omit [DecidableEq X] in
theorem Weak.submass {W V : X × X → ℝ} {ζ : ℝ} (h : Weak W V ζ)
    {x y : X → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ uniform X i)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ uniform X i) :
    |volume (tensor x y) W - volume (tensor x y) V| ≤ ζ := by
  obtain ⟨f,hf,he⟩ := sub_test hx
  obtain ⟨g,hg,he'⟩ := sub_test hy
  have ht := h f g hf hg
  rw [integral_rescaled (a := 1) (b := 1) (x := x) (y := y) _
    (by simpa only [one_mul] using he) (by simpa only [one_mul] using he')] at ht
  simpa only [volume,mul_sub,sum_sub_distrib,one_mul] using ht

#print axioms weak_approx
#print axioms Weak.submass
end
end RegularityTowerHeight
