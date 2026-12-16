import Papers.RegularityTowerHeight.Refinement
import Papers.RegularityTowerHeight.Doob

/- U4. A chain of partitions and the averaging identities along the chain. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {P Q : Cells X}

theorem project_sub (P : Cells X) (f g : X → ℝ) (x : X) :
    project P (fun y => f y - g y) x = project P f x - project P g x := by
  simp only [project,average,sum_sub_distrib,sub_div]

theorem project_nested (h : Finer Q P) (f : X → ℝ) (x : X) :
    project P (project Q f) x = project P f x := by
  let g := fun y => if y ∈ P.part x then (1:ℝ) else 0
  have hg : constantOn P g := by
    intro i j he
    simp only [g,P.mem_part_iff_part_eq_part (mem_univ _) (mem_univ x),he]
  have ht := project_test Q f g (hg.finer h)
  have he : univ.filter (fun y => y ∈ P.part x) = P.part x := by ext; simp
  simp only [g,mul_ite,mul_one,mul_zero,← sum_filter,he] at ht
  rw [project,project,average,average,ht]

theorem finer_chain {C : ℕ → Cells X} (h : ∀ i, Finer (C (i+1)) (C i))
    {i j : ℕ} (hij : i ≤ j) : Finer (C j) (C i) := by
  induction j, hij using Nat.le_induction with
  | base => exact Finer.refl _
  | succ j _ ih => exact (h j).trans ih

theorem build_chain [Nonempty X] {W : X × X → ℝ}
    (hw : ∀ z, 0 ≤ W z ∧ W z ≤ 1) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℕ → Cells X, (C 0).parts.card ≤ 1 ∧
      (∀ i, (C (i+1)).parts.card ≤ nextBound ξ (C i).parts.card) ∧
      (∀ i, Ready W ξ (C i) (C (i+1))) := by
  choose next hn hh using fun P : Cells X => U3 P hw hξ
  let start := splitBy (fun _ : X => ())
  let C : ℕ → Cells X := Nat.rec start (fun _ P => next P)
  exact ⟨C,(split_size (fun _ : X => ())).trans (by simp),fun i => hn (C i),fun i => hh (C i)⟩

def full (C : ℕ → Cells X) (i : ℕ) := blocks (C i) (C i)
def half (C : ℕ → Cells X) (i : ℕ) := blocks (C (i+1)) (C i)
def increment (C : ℕ → Cells X) (W : X × X → ℝ) (i : ℕ) (z : X × X) :=
  project (full C (i+1)) W z - project (half C i) W z

def deltaE (C : ℕ → Cells X) (W : X × X → ℝ) (L : ℕ) :=
  index (full C L) W - index (full C 0) W

variable {C : ℕ → Cells X} (hC : ∀ i, Finer (C (i+1)) (C i)) (W : X × X → ℝ)

include hC in
theorem deltaE_nonneg (L : ℕ) : 0 ≤ deltaE C W L :=
  sub_nonneg.mpr (index_mono ((finer_chain hC (Nat.zero_le L)).blocks
    (finer_chain hC (Nat.zero_le L))) W)

include hC in
theorem increments_sq (L : ℕ) :
    ∑ i : Fin L, squareAvg (increment C W i) ≤ deltaE C W L := by
  rw [Fin.sum_univ_eq_sum_range (fun i => squareAvg (increment C W i))]
  unfold deltaE
  induction L with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h₁ : Finer (half C n) (full C n) := (hC n).blocks (Finer.refl _)
    have h₂ : Finer (full C (n+1)) (half C n) := (Finer.refl _).blocks (hC n)
    have he : squareAvg (increment C W n) = index (full C (n+1)) W - index (half C n) W :=
      index_diff h₂ W
    linarith only [ih,he,index_mono h₁ W]

include hC in
theorem window_max (L : ℕ) :
    ∃ M : X × X → ℝ, (∀ z, 0 ≤ M z) ∧ squareAvg M ≤ 4 * deltaE C W L ∧
      ∀ i < L, ∀ z, |project (half C i) W z - project (full C 0) W z| ≤ M z := by
  have hn (i : ℕ) : Finer (half C (i+1)) (half C i) := (hC _).blocks (hC _)
  let F := fun z => project (full C L) W z - project (full C 0) W z
  obtain ⟨M,h₀,hmax,hsq⟩ := finite_doob (half C) hn F L
  have hb := finer_chain hC (Nat.zero_le L)
  have hd : squareAvg F = deltaE C W L := index_diff (hb.blocks hb) W
  refine ⟨M,h₀,hsq.trans_eq (by rw [hd]),?_⟩
  intro i hi z
  have h₁ : Finer (full C L) (half C i) :=
    (finer_chain hC hi).blocks (finer_chain hC hi.le)
  have h₂ : Finer (half C i) (full C 0) :=
    (finer_chain hC (Nat.zero_le _)).blocks (finer_chain hC (Nat.zero_le _))
  have h := hmax i hi z
  unfold F at h
  rw [project_sub,project_nested h₁,project_of_constant ((project_const _ W).finer h₂)] at h
  exact h

theorem light_window [Nonempty X] (C : ℕ → Cells X) (hW : ∀ z, |W z| ≤ 1)
    (L N : ℕ) (hN : 0 < N) :
    ∃ j < N, deltaE (fun i => C (j*L+i)) W L ≤ 1 / N := by
  let E := fun i => index (full C (i*L)) W
  have hsum : (∑ i ∈ range N, (E (i+1) - E i)) = E N - E 0 := by
    clear hN
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      rw [ih]; ring
  have hu : E N - E 0 ≤ 1 :=
    (sub_le_self _ (squareAvg_nonneg _)).trans ((index_le _ _).trans (squareAvg_le hW))
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  by_contra! h
  have hlt : (∑ _i ∈ range N, 1 / (N:ℝ)) < ∑ i ∈ range N, (E (i+1) - E i) := by
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hN.ne') fun i hi => ?_
    have hh := h i (mem_range.mp hi)
    simpa only [deltaE,full,Nat.add_zero,E,Nat.succ_mul] using hh
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ hN'.ne',hsum] at hlt
  exact hu.not_gt hlt

#print axioms build_chain
#print axioms light_window
#print axioms window_max
#print axioms increments_sq
end
end RegularityTowerHeight
