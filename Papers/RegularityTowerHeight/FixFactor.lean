import Papers.RegularityTowerHeight.TableCount
import Papers.RegularityTowerHeight.EntryChange
import Papers.RegularityTowerHeight.SimultaneousBD

/- v2 Lemma 3.1. Choose one table before all subcouplings, with arbitrary fixed weights for the other factors. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Real
abbrev Masks := Choices × Choices × Choices
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] [DecidableEq I] [Nonempty X] [Nonempty Y] [Nonempty I]
  {read : X × Y → I} {θ p : ℝ} {n K : ℕ}

abbrev Experiments (X Y : Type*) [Fintype X] [Fintype Y] :=
  Masks × Matchings X × Matchings Y

omit [Nonempty X] [Nonempty Y] [DecidableEq I] [Nonempty I] in
theorem experiments_lt (h : Small θ) (hn : 1 ≤ θ^1000*n)
    (hX : Fintype.card X ≤ K) (hY : Fintype.card Y ≤ K)
    (hk : K ≤ n*nextSize θ n) (hK : 1 ≤ K) (hD : n*K ≤ Fintype.card I) :
    2*(Fintype.card (Experiments X Y):ℝ) < exp (Fintype.card I*(accuracy θ)^2/2) := by
  have hl {k : ℕ} (hu : k ≤ K) : (k+1)^k ≤ costCount K :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right hu 1) k).trans
      (Nat.pow_le_pow_right (by omega) hu)
  have hr : Fintype.card (Experiments X Y) ≤ 64 * (costCount K * costCount K) := by
    simp only [Experiments,Masks,Choices,Fintype.card_prod,Fintype.card_bool]
    exact Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul
      (matching_count.trans (hl hX)) (matching_count.trans (hl hY)))
  have hr' := Nat.cast_le (α := ℝ) |>.mpr hr
  push_cast at hr'
  exact lt_of_le_of_lt (by linarith only [hr']) (many_entries h hn hk hK hD)

def readPair (read : X × Y → I) (b : Choices) (Z : I → Bool) (z : Copies X Y) :=
  sampled b (read (endpoint false z)) (read (endpoint true z)) Z

def readMean (read : X × Y → I) (p : ℝ) (b : Choices) (z : Copies X Y) :=
  pairMean p b (read (endpoint false z) = read (endpoint true z))

theorem fix_factor (h : Small θ) (hn : 1 ≤ θ^1000*n)
    (hX : Fintype.card X ≤ K) (hY : Fintype.card Y ≤ K) (hk : K ≤ n*nextSize θ n)
    (hD : n*K ≤ Fintype.card I) (hr : BalancedRead read)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (b : Masks → Choices)
    (C : Masks → Copies X Y → ℝ) (hc : ∀ m, Bounded (C m)) :
    ∃ Z : I → Bool, ∀ m μ ν, Subcoupling μ → Subcoupling ν →
      |volume (tensor μ ν) (fun z => C m z * (readPair read (b m) Z z - readMean read p (b m) z))|
        ≤ accuracy θ := by
  let F := fun (j : Experiments X Y) (Z : I → Bool) =>
    volume (tensor (partialLaw j.2.1.val) (partialLaw j.2.2.val))
      (fun z => C j.1 z * readPair read (b j.1) Z z)
  have ht := h.pos
  obtain ⟨Z,hz⟩ := table_choice hp hp' F
    (fun j => entry_change j.2.1.property j.2.2.property hr (b j.1) (C j.1) (hc _))
    (by exact div_pos (pow_pos ht 80) (by norm_num) : 0 < accuracy θ)
    (experiments_lt h hn hX hY hk (Fintype.card_pos.trans_le hX) hD)
  refine ⟨Z,fun m μ ν hm hv => two_copy_tests hm hv _ fun f g => ?_⟩
  have hh := hz (m,f,g)
  simp only [F,readPair] at hh
  rw [vol_comm (trials I p)] at hh
  simp only [vol_smul,sampled_mean hp hp'] at hh
  simp only [readPair,readMean,mul_sub,vol_sub]
  exact hh.le
end V2

#print axioms V2.experiments_lt
#print axioms V2.fix_factor
end
end RegularityTowerHeight
