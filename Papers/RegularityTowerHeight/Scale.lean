import Papers.RegularityTowerHeight.Grid
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp

/- U1. Compactness on finite probability tables lets each pair of scales
attain its supremum. The countable sum below has an explicit summability proof. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem compact_tests (μ : X → ℝ) (a : ℝ) : IsCompact {f | TestAt μ f a} := by
  have h : {f | TestAt μ f a} =
      Set.Icc (0 : X → ℝ) (fun _ => 1) ∩ {f | (∑ x, μ x * f x) ≤ a} := by
    ext f
    change ((∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ _) ↔ (((∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1)) ∧ _)
    rw [forall_and]
    rfl
  rw [h]
  exact isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)

def value (μ : X → ℝ) (ν : Y → ℝ) (D : X × Y → ℝ) (a b : ℝ)
    (z : (X → ℝ) × (Y → ℝ)) :=
  |integral₂ μ ν D z.1 z.2 / Real.sqrt (a*b)|

def C (μ : X → ℝ) (ν : Y → ℝ) (D : X × Y → ℝ) (a b : ℝ) :=
  sSup (value μ ν D a b '' ({f | TestAt μ f a} ×ˢ {g | TestAt ν g b}))

theorem optimal (μ : X → ℝ) (ν : Y → ℝ) (D : X × Y → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ z : (X → ℝ) × (Y → ℝ), TestAt μ z.1 a ∧ TestAt ν z.2 b ∧ value μ ν D a b z = C μ ν D a b ∧
      ∀ f g, TestAt μ f a → TestAt ν g b → value μ ν D a b (f,g) ≤ value μ ν D a b z := by
  let s := {f | TestAt μ f a} ×ˢ {g | TestAt ν g b}
  have hc : IsCompact s := (compact_tests μ a).prod (compact_tests ν b)
  have hs : s.Nonempty := by
    refine ⟨(0,0), ?_, ?_⟩
    · exact ⟨fun _ => ⟨le_rfl,zero_le_one⟩, by simpa using ha⟩
    · exact ⟨fun _ => ⟨le_rfl,zero_le_one⟩, by simpa using hb⟩
  have hcont : Continuous (value μ ν D a b) := by
    unfold value integral₂ dot tensor
    fun_prop
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn hs hcont.continuousOn
  refine ⟨z,hz.1,hz.2,?_,fun f g hf hg => hm (show (f,g) ∈ s from ⟨hf,hg⟩)⟩
  have hgreat : IsGreatest (value μ ν D a b '' s) (value μ ν D a b z) :=
    ⟨⟨z,hz,rfl⟩,by rintro _ ⟨x,hx,rfl⟩; exact hm hx⟩
  exact hgreat.csSup_eq.symm

theorem value_le_C {μ : X → ℝ} {ν : Y → ℝ} (D : X × Y → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {f : X → ℝ} {g : Y → ℝ}
    (hf : TestAt μ f a) (hg : TestAt ν g b) :
    |integral₂ μ ν D f g / Real.sqrt (a*b)| ≤ C μ ν D a b := by
  obtain ⟨_,_,_,h₁,h₂⟩ := optimal μ ν D ha hb
  exact (h₂ _ _ hf hg).trans_eq h₁

variable {μ : X → ℝ} {ν : Y → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (D : X × Y → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)

include hμ hν ha hb in
theorem scale_grid (m n : ℕ) :
    ∑ p : Grid m n, C μ ν D (cap a p.1) (cap b p.2) ^ 2 ≤ 64 * dot (tensor μ ν) D D := by
  choose z hz using fun p : Grid m n =>
    optimal μ ν D (cap_pos ha p.1).le (cap_pos hb p.2).le
  refine le_trans (le_of_eq (sum_congr rfl fun p _ => ?_))
    (grid_gram hμ hν D ha hb (fun p => (z p).1) (fun p => (z p).2)
      (fun p => (hz p).1) (fun p => (hz p).2.1))
  rw [← (hz p).2.2.1, value, sq_abs]

include hμ hν ha hb in
theorem scale_finite (s : Finset (ℕ × ℕ)) :
    ∑ p ∈ s, C μ ν D (cap a p.1) (cap b p.2) ^ 2 ≤ 64 * dot (tensor μ ν) D D := by
  let m := s.sup Prod.fst + 1
  let n := s.sup Prod.snd + 1
  have hs : s ⊆ range m ×ˢ range n := by
    intro p hp
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup hp)),
      mem_range.mpr (Nat.lt_succ_of_le (le_sup hp))⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  have h := scale_grid hμ hν D ha hb m n
  rw [sum_product]
  rw [Fintype.sum_prod_type] at h
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n,
    C μ ν D (cap a i) (cap b j) ^ 2)]
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h
  exact (Fin.sum_univ_eq_sum_range (fun j => C μ ν D (cap a i) (cap b j)^2) n).symm

include hμ hν ha hb in
theorem U1 :
    Summable (fun p : ℕ × ℕ => C μ ν D (cap a p.1) (cap b p.2) ^ 2) ∧
    ∑' p : ℕ × ℕ, C μ ν D (cap a p.1) (cap b p.2) ^ 2 ≤ 64 * dot (tensor μ ν) D D :=
  ⟨summable_of_sum_le (fun _ => sq_nonneg _) (scale_finite hμ hν D ha hb),
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (scale_finite hμ hν D ha hb)⟩

#print axioms optimal
#print axioms U1
end
end RegularityTowerHeight
