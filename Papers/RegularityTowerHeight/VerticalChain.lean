import Papers.RegularityTowerHeight.LagEnergy

/- v2 §2.4. Follow column energy only, on successive blocks of L one-sided refinements. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] [DecidableEq X] {C : ℕ → Cells X}
    {W M : X × X → ℝ} {ξ : ℝ} {L : ℕ}

structure ChainClean (C : ℕ → Cells X) (W : X × X → ℝ) (ξ : ℝ) : Prop where
  nested : ∀ i, Finer (C (i+1)) (C i)
  cut : ∀ i, clean (C i) (C (i+1)) W ξ

def oneCost (ξ : ℝ) (m : ℕ) := m * 2^(m*⌊1/ξ^2⌋₊)

theorem vertical_chain [Nonempty X] (hw : Bounded W) (hξ : 0 < ξ) :
    ∃ C : ℕ → Cells X, (C 0).parts.card ≤ 1 ∧
      (∀ i, (C (i+1)).parts.card ≤ oneCost ξ (C i).parts.card) ∧ ChainClean C W ξ := by
  choose next hf hn hc using fun P : Cells X =>
    one_sided (W := W) (fun z => (abs_of_nonneg (hw z).1).trans_le (hw z).2) hξ P P
  let start := splitBy (fun _ : X => ())
  let C : ℕ → Cells X := Nat.rec start (fun _ P => next P)
  exact ⟨C,(split_size (fun _ : X => ())).trans (by simp),fun i => hn (C i),
    fun i => hf (C i),fun i => hc (C i)⟩

def axes (C : ℕ → Cells X) (j : ℕ) := blocks (points X) (C j)
def jump (C : ℕ → Cells X) (W : X × X → ℝ) (i : ℕ) (z : X × X) :=
  column (C (i+1)) W z - column (C i) W z

def rise (C : ℕ → Cells X) (W : X × X → ℝ) (L : ℕ) :=
  vertical (C L) W - vertical (C 0) W

theorem jump_energy (h : ChainClean C W ξ) (L : ℕ) :
    (∑ i : Fin L, squareAvg (jump C W i)) = rise C W L := by
  have ht (i : ℕ) : squareAvg (jump C W i) = vertical (C (i+1)) W - vertical (C i) W :=
    index_diff ((Finer.refl _).blocks (h.nested i)) W
  rw [Fin.sum_univ_eq_sum_range (fun i => squareAvg (jump C W i))]
  simp_rw [ht]
  exact sum_range_sub (fun i => vertical (C i) W) L

theorem light_block [Nonempty X] (C : ℕ → Cells X) (hW : ∀ z, |W z| ≤ 1)
    (L N : ℕ) (hN : 0 < N) :
    ∃ j < N, rise (fun i => C (j*L+i)) W L ≤ 1 / N := by
  let E := fun i => vertical (C (i*L)) W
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
    simpa only [rise,Nat.add_zero,E,Nat.succ_mul] using hh
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ hN'.ne',hsum] at hlt
  exact hu.not_gt hlt
end V2

#print axioms V2.vertical_chain
#print axioms V2.jump_energy
#print axioms V2.light_block
end
end RegularityTowerHeight
