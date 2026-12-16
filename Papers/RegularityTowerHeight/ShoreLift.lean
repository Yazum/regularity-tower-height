import Papers.RegularityTowerHeight.ShoreDraw
import Papers.RegularityTowerHeight.ShoreParameters
import Papers.RegularityTowerHeight.ShoreCounts

/- §5.2. Fractional tests on an arbitrary equitable pair of blocks. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace Shores
variable {n : ℕ} {G : Fin n → Fin n → Bool} {p : Params} {s t : Finset (Fin n)}

theorem fair_fractional (h : fair G p s t) (hs : s.Nonempty) (ht : t.Nonempty)
    (hsz : 1 ≤ (#s : ℝ)*p.u) (htz : 1 ≤ (#t : ℝ)*p.v)
    (w v : Fin n → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1)
    (hv : ∀ j ∈ t, 0 ≤ v j ∧ v j ≤ 1)
    (hm : (#s : ℝ)*(2*p.u) ≤ ∑ i ∈ s, w i) (hn : (#t : ℝ)*(2*p.v) ≤ ∑ j ∈ t, v j) :
    |RegularityTowerHeight.density (binary G) s t w v - edgeMean G s t| ≤ p.ε := by
  have hm' : p.u * (#s : ℝ) + 1 ≤ ∑ i ∈ s, w i := by linarith
  have hn' : p.v * (#t : ℝ) + 1 ≤ ∑ i ∈ t, v i := by linarith
  have hp : 0 < ((∑ i ∈ s, w i) * ∑ j ∈ t, v j) := mul_pos (by linarith) (by linarith)
  have hnum := fractional_numerator s t (binary G) w v (d := edgeMean G s t)
    (ε := p.ε) hs ht hw hv hm' hn' (by
      intro a ha b hb ka kb
      have hd := h a ha b hb ka kb
      have ht' : 0 < (#a:ℝ)*(#b:ℝ) := mul_pos (by linarith) (by linarith)
      rw [edgeMean,div_sub' ht'.ne',abs_div,abs_of_pos ht',div_le_iff₀ ht'] at hd
      rw [mul_comm (edgeMean G s t)]
      exact hd)
  rw [RegularityTowerHeight.density,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,
    mul_comm _ (edgeMean G s t)]
  exact hnum

def inflate (p : Params) : Params :=
  ⟨50 * max p.u p.v,50 * max p.u p.v,50 * p.b,50 * p.ε⟩

def unitGood (D : Table n) (p : Params) (s t : Finset (Fin n)) :=
  ∀ (w v : Fin n → ℝ),
    (∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) → (∀ j ∈ t, 0 ≤ v j ∧ v j ≤ 1) →
    (#s : ℝ)*p.u ≤ ∑ i ∈ s, w i → (#t : ℝ)*p.v ≤ ∑ j ∈ t, v j →
      |RegularityTowerHeight.density D s t w v -
        RegularityTowerHeight.density D s t (fun _ => 1) (fun _ => 1)| ≤ p.ε

def unitRegular (D : Table n) (p : Params)
    (P Q : Finpartition (univ : Finset (Fin n))) :=
  ∃ B ⊆ P.parts ×ˢ Q.parts, (∑ z ∈ B, mass z.1 * mass z.2) ≤ p.b ∧
    ∀ s ∈ P.parts, ∀ t ∈ Q.parts, (s,t) ∉ B → unitGood D p s t

theorem unit_side {M : ℕ} {P : Finpartition (univ : Finset (Fin n))}
    (hP : P.IsEquipartition) (hm : 0 < #P.parts) (hM : #P.parts ≤ M)
    (hs : s ∈ P.parts) {d : ℝ} (hd : 0 < d) :
    d*n/M ≤ (#s : ℝ)*(2*d) := by
  have hm' : 0 < (#P.parts : ℝ) := by exact_mod_cast hm
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hm.trans_le hM
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hm.trans_le (card_bound P)
  have hl := (mass_bounds P hP hm hs).1
  unfold mass at hl
  rw [div_le_div_iff₀ (by positivity) hn',one_mul] at hl
  have hk : (n : ℝ) ≤ (#s : ℝ) * (2*M) :=
    hl.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hM) (by norm_num)) (Nat.cast_nonneg _))
  rw [div_le_iff₀ hM']
  linarith only [mul_le_mul_of_nonneg_left hk hd.le]

end Shores

#print axioms Shores.fair_fractional
#print axioms Shores.unit_side
end
end RegularityTowerHeight
