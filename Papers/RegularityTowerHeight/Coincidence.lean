import Papers.RegularityTowerHeight.CopyProjection

/- v2 §3.3. The nine coincidence patterns of the two row and two column types. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {μ : X × X → ℝ} {ν : Y × Y → ℝ} {f : X → A} {g : Y → B}

abbrev Kind := Option Bool

def kind (f : X → A) (x : X × X) : Kind :=
  if x.1 = x.2 then some true else if f x.1 = f x.2 then some false else none

omit [Fintype X] [Fintype A] in
theorem kind_type (f : X → A) (x : X × X) : kind f x = some true ↔ x.1 = x.2 := by
  by_cases h : x.1 = x.2 <;> simp [kind,h]

omit [Fintype X] [Fintype A] in
theorem kind_old (f : X → A) (x : X × X) : kind f x ≠ none ↔ f x.1 = f x.2 := by
  by_cases h : x.1 = x.2 <;> simp [kind,h]

def projectCopies (f : X → A) (g : Y → B) (z : Copies X Y) :=
  (bothMap f z.1,bothMap g z.2)

def pieces (μ : X × X → ℝ) (f : X → A) (i : Kind) :=
  restrictedImage μ f (fun x => kind f x = i)

theorem piece_sum (μ : X × X → ℝ) (ν : Y × Y → ℝ) (f : X → A) (g : Y → B)
    (D : Copies A B → ℝ) (c : Kind × Kind → ℝ) :
    volume (tensor μ ν) (fun z => c (kind f z.1,kind g z.2)*D (projectCopies f g z)) =
      ∑ i, ∑ j, c (i,j)*volume (tensor (pieces μ f i) (pieces ν g j)) D := by
  have hv (i j : Kind) :
      volume (tensor (pieces μ f i) (pieces ν g j)) D =
      volume (tensor μ ν) (fun z => flag (kind f z.1 = i)*
        (flag (kind g z.2 = j)*D (projectCopies f g z))) := by
    rw [pieces,pieces,restrictedImage,restrictedImage,volume_image₂]
    refine sum_congr rfl fun z _ => ?_
    simp only [tensor,projectCopies]
    ring
  simp_rw [hv,← vol_smul,← vol_sum]
  refine congrArg _ (funext fun z => ?_)
  simp [flag]

theorem nine_tests (hm : Subcoupling μ) (hn : Subcoupling ν) (hf : UniformMap f)
    (hg : UniformMap g) (D : Copies A B → ℝ) (c : Kind × Kind → ℝ)
    (hc : Bounded c) {r : ℝ}
    (hd : ∀ u v, Subcoupling u → Subcoupling v → |volume (tensor u v) D| ≤ r) :
    |volume (tensor μ ν) (fun z =>
      c (kind f z.1,kind g z.2)*D (projectCopies f g z))| ≤ 9*r := by
  have hh (i j) :
      |c (i,j)*volume (tensor (pieces μ f i) (pieces ν g j)) D| ≤ r := by
    rw [abs_mul,abs_of_nonneg (hc _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc _).2).trans
      (hd _ _ (hm.restrict hf _) (hn.restrict hg _))
  rw [piece_sum]
  have hi (i : Kind) : |∑ j, c (i,j)*volume (tensor (pieces μ f i) (pieces ν g j)) D| ≤
      ∑ _ : Kind, r := (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => hh i j)
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => hi i).trans_eq ?_)
  norm_num [Kind]
  ring
end V2

#print axioms V2.kind_type
#print axioms V2.kind_old
#print axioms V2.piece_sum
#print axioms V2.nine_tests
end
end RegularityTowerHeight
