import Papers.RegularityTowerHeight.IntegerConversion
import Papers.RegularityTowerHeight.RoundingCost
import Papers.RegularityTowerHeight.ShoreCounts

/- §78. Equal block counts on the two shores for all sufficiently large
orders. One pair of partitions satisfies the two budget conventions. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace Shores

def RectMixed {X Y : Type} [Fintype X] [Fintype Y] (W : X × Y → ℝ)
    (u v b ε : ℝ) (k : ℕ) :=
  ∃ (J I : Type) (_fj : Fintype J) (_fi : Fintype I) (p : J → ℝ) (q : I → ℝ)
      (K : J → X → ℝ) (D : I → Y → ℝ),
    Fintype.card J ≤ k ∧ Fintype.card I ≤ k ∧ Mixture p K ∧ Mixture q D ∧
      expense W u v ε p q K D ≤ b

def matrix {n : ℕ} (G : Fin n → Fin n → Bool) (z : Fin n × Fin n) : ℝ :=
  if G z.1 z.2 then 1 else 0

theorem matrix_bounds {n : ℕ} (G : Fin n → Fin n → Bool) : Bounded (matrix G) := by
  intro z;unfold matrix;split <;> norm_num

theorem both_budgets {n m : ℕ} {p : Params} (G : Fin n → Fin n → Bool)
    (P Q : Cells (Fin n)) (hP : P.IsEquipartition) (hQ : Q.IsEquipartition)
    (h1 : P.parts.card = m) (h2 : Q.parts.card = m) (hm : 0 < m)
    (h : ((faults (matrix G) (4*(p.u/4)) (4*(p.v/4)) (4*(p.ε/4)) P Q).card:ℝ) ≤
      (m:ℝ)^2 * (3*(p.b/12))) : massOK G p P Q ∧ countOK G p P Q := by
  rw [show 4*(p.u/4) = p.u by ring,show 4*(p.v/4) = p.v by ring,
    show 4*(p.ε/4) = p.ε by ring] at h
  change ((failures G p P Q).card:ℝ) ≤ _ at h
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  constructor
  · refine (mass_card_comparison G p P Q hP hQ (by omega) (by omega)).2.trans ?_
    rw [h1,h2,div_le_iff₀ (by positivity)]
    linarith only [h]
  · unfold countOK
    rw [h1,h2]
    linarith only [h,Nat.cast_nonneg (α := ℝ) (failures G p P Q).card]

theorem large_of_mixture {p : Params} {h : ℕ} (h0 : 0 < p.lo) (h1 : p.hi ≤ 1)
    (hh : 5 ≤ tower h) (ht : 1000 ≤ (p.lo/12)^3 * tower h)
    (hM : ∀ n, 0 < n → ∀ G : Fin n → Fin n → Bool,
      RectMixed (matrix G) (p.u/4) (p.v/4) (p.b/12) (p.ε/4) (tower h)) (s w : Bool) :
    ∀ n ≥ tower (h+11), ∀ G : Fin n → Fin n → Bool,
      ∃ P Q : Cells (Fin n), P.IsEquipartition ∧ Q.IsEquipartition ∧
        ⌈p.b⁻¹⌉₊ ≤ P.parts.card ∧ ⌈p.b⁻¹⌉₊ ≤ Q.parts.card ∧
        P.parts.card ≤ tower (h+2) ∧ Q.parts.card ≤ tower (h+2) ∧
        (s = true → P.parts.card = Q.parts.card) ∧
        (if w then massOK G p P Q else countOK G p P Q) := by
  have hu : p.lo ≤ p.u := (min_le_left _ _).trans (min_le_left _ _)
  have hv : p.lo ≤ p.v := (min_le_left _ _).trans (min_le_right _ _)
  have he : p.lo ≤ p.ε := (min_le_right _ _).trans (min_le_right _ _)
  have hb : p.lo ≤ p.b := (min_le_right _ _).trans (min_le_left _ _)
  have hu' : p.u ≤ 1 := (le_max_left _ _).trans ((le_max_left _ _).trans h1)
  have hv' : p.v ≤ 1 := (le_max_right _ _).trans ((le_max_left _ _).trans h1)
  have hd : 0 < p.lo/12 := by positivity
  let m := tower (h+2)
  have hm : 0 < m := (Nat.zero_le _).trans_lt (tower_lower _)
  have hk := colour_budget hd (by linarith) hh ht
  have hmin : ⌈p.b⁻¹⌉₊ ≤ m := by
    apply Nat.ceil_le.mpr
    rw [← one_div,div_le_iff₀ (h0.trans_le hb),mul_comm]
    have ht' : (5:ℝ) ≤ tower h := by exact_mod_cast hh
    exact (show (1:ℝ) ≤ tower h by linarith).trans (hk.trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
  have hk' : (tower h:ℝ) ≤ p.b/12 * (m:ℝ) :=
    hk.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  intro n hn G
  have hmn : m ≤ n := (tower_mono (show h+2 ≤ h+11 by omega)).trans hn
  haveI : Nonempty (Fin n) := ⟨⟨0,hm.trans_le hmn⟩⟩
  obtain ⟨J,I,fj,fi,q,r,K,D,hJ,hI,hq,hr,hE⟩ := hM n (hm.trans_le hmn) G
  obtain ⟨H,ζ,hw,hτ,hζ⟩ := rounding_parameters (matrix_bounds G) hd hh ht (by simpa using hn)
  obtain ⟨P,Q,hP,hQ,hc,hd',hcost⟩ := rectangular_U5 hq hr hE (matrix_bounds G)
    (show 0 < p.lo/12/2 by positivity) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hm (by simpa using hmn)
    ((Nat.cast_le.mpr hJ).trans hk') ((Nat.cast_le.mpr hI).trans hk')
    H hw hτ hζ
  have hy := both_budgets (p := p) G P Q hP hQ hc hd' hm hcost
  exact ⟨P,Q,hP,hQ,hmin.trans_eq hc.symm,hmin.trans_eq hd'.symm,hc.le,hd'.le,
    fun _ => hc.trans hd'.symm,by split <;> first | exact hy.1 | exact hy.2⟩

theorem balanced_of_mixture {p : Params} {h : ℕ} (h0 : 0 < p.lo) (h1 : p.hi ≤ 1)
    (hh : 5 ≤ tower h) (ht : 1000 ≤ (p.lo/12)^3 * tower h)
    (hM : ∀ n, 0 < n → ∀ G : Fin n → Fin n → Bool,
      RectMixed (matrix G) (p.u/4) (p.v/4) (p.b/12) (p.ε/4) (tower h)) (s w : Bool) :
    Balanced s w p (tower (h+2)) := by
  exact ⟨tower (h+11),large_of_mixture h0 h1 hh ht hM s w⟩

end Shores

#print axioms Shores.both_budgets
#print axioms Shores.large_of_mixture
#print axioms Shores.balanced_of_mixture
end
end RegularityTowerHeight
