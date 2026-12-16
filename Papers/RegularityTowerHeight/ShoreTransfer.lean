import Papers.RegularityTowerHeight.ShoreLift

/- §5.2. Transfer both tests and the failure budget back to the finite type kernel. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace Shores
variable {n M : ℕ} {G : Fin n → Fin n → Bool} {p : Params} {D : Table n} {ξ : ℝ}
    {P Q : Finpartition (univ : Finset (Fin n))}

theorem unit_transfer (hp : 0 < p.lo) (hs : 50*p.hi ≤ 1)
    (hP : P.IsEquipartition) (hQ : Q.IsEquipartition)
    (hm : 0 < P.parts.card) (hl : 0 < Q.parts.card)
    (hM : P.parts.card ≤ M) (hL : Q.parts.card ≤ M)
    (hn : (M:ℝ)*(2/p.lo+1) ≤ n) (hc : Close D (binary G) ξ)
    (hξ : ξ ≤ p.lo^4/(100*(M:ℝ)^2))
    {s t : Finset (Fin n)} (ha : s ∈ P.parts) (hb : t ∈ Q.parts) (hg : fair G p s t) :
    unitGood D (inflate p) s t := by
  obtain ⟨hu,hv,_,he⟩ := params_bounds p
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hm.trans_le hM
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hm.trans_le (card_bound P)
  let a := p.lo * n / M
  have ha' : 0 < a := by unfold a;positivity
  have hcut : ξ * (n:ℝ)^2 ≤ (p.lo^2/100)*(a*a) := by
    refine (mul_le_mul_of_nonneg_right hξ (sq_nonneg _)).trans_eq ?_
    unfold a
    field_simp
  have hx := unit_side hP hm hM ha hp
  have hy := unit_side hQ hl hL hb hp
  have full (u : Finset (Fin n)) (h : a ≤ (#u:ℝ)*(2*p.lo)) : a ≤ ∑ _i ∈ u, (1:ℝ) := by
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith))
  have hd := density_stability hc (fun _ _ => ⟨zero_le_one,le_rfl⟩)
    (fun _ _ => ⟨zero_le_one,le_rfl⟩) ha' (by positivity : 0 ≤ p.lo^2/100)
    hcut (full s hx) (full t hy)
  rw [binary_full] at hd
  intro w v hw hv' hw' hv''
  have hs' := (mul_le_mul_of_nonneg_left
    (show 2*p.u ≤ (inflate p).u by
      simp only [inflate];linarith [le_max_left p.u p.v]) (Nat.cast_nonneg _)).trans hw'
  have ht' := (mul_le_mul_of_nonneg_left
    (show 2*p.v ≤ (inflate p).v by
      simp only [inflate];linarith [le_max_right p.u p.v]) (Nat.cast_nonneg _)).trans hv''
  have sx := mul_le_mul_of_nonneg_left hu.1 (Nat.cast_nonneg (α := ℝ) s.card)
  have sy := mul_le_mul_of_nonneg_left hv.1 (Nat.cast_nonneg (α := ℝ) t.card)
  have hsub := density_stability hc hw hv' ha' (by positivity : 0 ≤ p.lo^2/100) hcut
    (show a ≤ ∑ i ∈ s, w i by unfold a;linarith only [hx,sx,hs'])
    (show a ≤ ∑ j ∈ t, v j by unfold a;linarith only [hy,sy,ht'])
  have hf := fair_fractional hg (P.nonempty_of_mem_parts ha) (Q.nonempty_of_mem_parts hb)
    (by linarith only [sx,size_margin P hp hP hm hM hn ha])
    (by linarith only [sy,size_margin Q hp hQ hl hL hn hb]) w v hw hv' hs' ht'
  rw [abs_le] at hd hsub hf ⊢
  have hsq : p.lo^2 ≤ p.lo := by nlinarith [show p.lo ≤ 1 by linarith]
  change -(50*p.ε) ≤ _ ∧ _ ≤ 50*p.ε
  constructor <;> linarith only [hd,hsub,hf,he.1,hsq,hp]

theorem regular_lift (hp : 0 < p.lo) (hs : 50*p.hi ≤ 1)
    (hP : P.IsEquipartition) (hQ : Q.IsEquipartition)
    (hm : 0 < P.parts.card) (hl : 0 < Q.parts.card)
    (hM : P.parts.card ≤ M) (hL : Q.parts.card ≤ M)
    (hn : (M:ℝ)*(2/p.lo+1) ≤ n) (hc : Close D (binary G) ξ)
    (hξ : ξ ≤ p.lo^4/(100*(M:ℝ)^2))
    (hb : countOK G p P Q) : unitRegular D (inflate p) P Q := by
  refine ⟨failures G p P Q,filter_subset _ _,(weighted_of_count G p P Q hP hQ hm hl hb).trans ?_,
    fun s ha t hbt h => unit_transfer hp hs hP hQ hm hl hM hL hn hc hξ ha hbt ?_⟩
  · change 4*p.b ≤ 50*p.b
    linarith [(params_bounds p).2.2.1.1]
  · by_contra hg
    exact h (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hbt⟩,hg⟩)

end Shores

#print axioms Shores.unit_transfer
#print axioms Shores.regular_lift
end
end RegularityTowerHeight
