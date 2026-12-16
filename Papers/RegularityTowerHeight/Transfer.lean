import Papers.RegularityTowerHeight.Fractional
import Papers.RegularityTowerHeight.Blocks
import Papers.RegularityTowerHeight.Height

/- L6: deterministic transfer on a common uniform refinement.
No assumption that a partition ignores the refined labels. -/
namespace RegularityTowerHeight
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

abbrev Table (n : ℕ) := Fin n → Fin n → ℝ

/-- Localized fractional cut tests, normalized by the ambient square. -/
def Close (D E : Table n) (ξ : ℝ) : Prop :=
  ∀ (s t : Finset (Fin n)) (w v : Fin n → ℝ),
    (∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) → (∀ j ∈ t, 0 ≤ v j ∧ v j ≤ 1) →
      |rect s t D w v - rect s t E w v| ≤ ξ * (n : ℝ)^2

def density (D : Table n) (s t : Finset (Fin n)) (w v : Fin n → ℝ) :=
  rect s t D w v / ((∑ i ∈ s, w i) * ∑ j ∈ t, v j)

def FractionalGood (D : Table n) (δ : ℝ) (s t : Finset (Fin n)) : Prop :=
  ∀ (w v : Fin n → ℝ),
    (∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) → (∀ j ∈ t, 0 ≤ v j ∧ v j ≤ 1) →
    (#s : ℝ)*δ ≤ ∑ i ∈ s, w i → (#t : ℝ)*δ ≤ ∑ j ∈ t, v j →
      |density D s t w v - density D s t (fun _ => 1) (fun _ => 1)| ≤ δ

/-- Internal exceptions are charged by mass and can include the diagonal. -/
def Regular (D : Table n) (δ : ℝ) (P : Finpartition (univ : Finset (Fin n))) : Prop :=
  ∃ B ⊆ P.parts ×ˢ P.parts, (∑ p ∈ B, mass p.1 * mass p.2) ≤ δ ∧
    ∀ s ∈ P.parts, ∀ t ∈ P.parts, (s,t) ∉ B → FractionalGood D δ s t

theorem density_stability {D E : Table n} {ξ a η : ℝ} (hc : Close D E ξ)
    {s t : Finset (Fin n)} {w v : Fin n → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (hv : ∀ j ∈ t, 0 ≤ v j ∧ v j ≤ 1)
    (ha : 0 < a) (hη : 0 ≤ η) (hξ : ξ * (n : ℝ)^2 ≤ η * (a*a))
    (hs : a ≤ ∑ i ∈ s, w i) (ht : a ≤ ∑ j ∈ t, v j) :
    |density D s t w v - density E s t w v| ≤ η := by
  have hp := mul_pos (ha.trans_le hs) (ha.trans_le ht)
  unfold density
  rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact (hc s t w v hw hv).trans
    (hξ.trans (mul_le_mul_of_nonneg_left (mul_le_mul hs ht ha.le (ha.trans_le hs).le) hη))

theorem density_full (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s t : Finset (Fin n)) :
    density (adjEntry G) s t (fun _ => 1) (fun _ => 1) = (G.edgeDensity s t : ℝ) := by
  simp only [density, rect, one_mul, sum_const, nsmul_eq_mul, mul_one, edge_sum,
    G.edgeDensity_def, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]

variable {ε ξ : ℝ} {M : ℕ} {P : Finpartition (univ : Finset (Fin n))}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : Table n}

theorem transfer_pair (he : 0 < ε) (he' : 50*ε ≤ 1)
    (hP : P.IsEquipartition) (hm : 0 < #P.parts) (hM : #P.parts ≤ M)
    (hn : (M : ℝ) * (2/ε+1) ≤ n) (hc : Close D (adjEntry G) ξ)
    (hξ : ξ ≤ ε^4 / (100 * (M : ℝ)^2))
    {s t : Finset (Fin n)} (hs : s ∈ P.parts) (ht : t ∈ P.parts) (hg : Good G ε s t) :
    FractionalGood D (50*ε) s t := by
  have hm' : 0 < (#P.parts : ℝ) := by exact_mod_cast hm
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hm.trans_le hM
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hm.trans_le (card_bound P)
  let a := ε * n / M
  have ha : 0 < a := by unfold a; positivity
  have hcut : ξ * (n : ℝ)^2 ≤ (ε^2 / 100) * (a*a) := by
    refine (mul_le_mul_of_nonneg_right hξ (sq_nonneg _)).trans_eq ?_
    unfold a
    field_simp
  have side (u : Finset (Fin n)) (hu : u ∈ P.parts) : a ≤ (#u : ℝ) * (2*ε) := by
    have hl := (mass_bounds P hP hm hu).1
    unfold mass at hl
    rw [div_le_div_iff₀ (by positivity) hn'] at hl
    have hle : (#P.parts : ℝ) ≤ M := by exact_mod_cast hM
    have hk : (n : ℝ) ≤ (#u : ℝ) * (2*M) := by
      rw [one_mul] at hl
      exact hl.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hle (by norm_num)) (Nat.cast_nonneg _))
    unfold a
    rw [div_le_iff₀ hM']
    linarith only [mul_le_mul_of_nonneg_left hk he.le]
  have full (u : Finset (Fin n)) (hu : u ∈ P.parts) : a ≤ ∑ _i ∈ u, (1:ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact (side u hu).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith))
  have hd := density_stability hc (fun _ _ => ⟨zero_le_one,le_rfl⟩)
    (fun _ _ => ⟨zero_le_one,le_rfl⟩) ha (by positivity : 0 ≤ ε^2 / 100)
    hcut (full s hs) (full t ht)
  rw [density_full] at hd
  intro w v hw hv hs' ht'
  have small (u : Finset (Fin n)) : (#u : ℝ)*(2*ε) ≤ (#u : ℝ)*(50*ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hx := (small s).trans hs'
  have hy := (small t).trans ht'
  have hsub := density_stability hc hw hv ha (by positivity : 0 ≤ ε^2 / 100)
    hcut ((side s hs).trans hx) ((side t ht).trans hy)
  have hfrac : |density (adjEntry G) s t w v - (G.edgeDensity s t : ℝ)| ≤ ε :=
    good_fractional G hg (P.nonempty_of_mem_parts hs) (P.nonempty_of_mem_parts ht)
      (le_trans (by norm_num) (size_margin P he hP hm hM hn hs))
      (le_trans (by norm_num) (size_margin P he hP hm hM hn ht)) w v hw hv hx hy
  rw [abs_le] at hd hfrac hsub ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right he' he.le]

theorem transfer_regular (he : 0 < ε) (he' : 50*ε ≤ 1)
    (hP : P.IsEquipartition) (hmin : ⌈ε⁻¹⌉₊ ≤ #P.parts) (hM : #P.parts ≤ M)
    (hbad : (#(Bad G ε P) : ℝ) ≤ (#P.parts : ℝ)^2 * ε)
    (hn : (M : ℝ) * (2/ε+1) ≤ n) (hc : Close D (adjEntry G) ξ)
    (hξ : ξ ≤ ε^4 / (100 * (M : ℝ)^2)) :
    Regular D (50*ε) P := by
  refine ⟨exceptions P G ε,?_,(exceptions_budget P G he hP hmin hbad).trans
    (by linarith), fun s hs t ht hex => ?_⟩
  · intro p h
    rw [mem_product]
    rcases mem_union.mp h with hd | hb
    · obtain ⟨h1,h2⟩ := mem_diag.mp hd
      exact ⟨h1, h2 ▸ h1⟩
    · obtain ⟨h1,h2,_⟩ := mem_offDiag.mp (mem_filter.mp hb).1
      exact ⟨h1,h2⟩
  · have hm := (Nat.ceil_pos.mpr (inv_pos.mpr he)).trans_le hmin
    exact transfer_pair he he' hP hm hM hn hc hξ hs ht (good_outside P G hs ht hex)

/-- A single sufficiently large realization rules out a universal upper bound.
The obstruction is stated on the same refined vertex space as the realization. -/
theorem transfer_obstruction (he : 0 < ε) (he' : 50*ε ≤ 1)
    (hn₀ : ⌈ε⁻¹⌉₊ ≤ n) (hn : (M : ℝ) * (2/ε+1) ≤ n) (hc : Close D (adjEntry G) ξ)
    (hξ : ξ ≤ ε^4 / (100 * (M : ℝ)^2))
    (obstruction : ∀ Q, Regular D (50*ε) Q → M < Q.parts.card) :
    M < R ε he := by
  by_contra! h
  obtain ⟨Q,hQ,hmin,hM,_,hb⟩ := (valid_iff he M).mpr h n hn₀ G
  exact (obstruction Q (transfer_regular he he' hQ hmin hM hb hn hc hξ)).not_ge hM

#print axioms transfer_pair
#print axioms transfer_regular
#print axioms transfer_obstruction
end
end RegularityTowerHeight
