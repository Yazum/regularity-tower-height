import Papers.RegularityTowerHeight.ShoreTransfer
import Papers.RegularityTowerHeight.Replicas
import Papers.RegularityTowerHeight.PaperShores

/- §5.2. Arbitrarily large common multiples of the two denominators suffice. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace Shores
variable {p : Params} {M : ℕ} {A B : Type*} [Fintype A] [Fintype B]
    {μ : A → ℝ} {ν : B → ℝ} {W : A → B → ℝ}

def Blocked (μ : A → ℝ) (ν : B → ℝ) (W : A → B → ℝ) (p : Params) (M : ℕ) :=
  ∀ n : ℕ, 0 < n → ∀ (X : Fin n → A) (Y : Fin n → B),
    HasLaw μ X → HasLaw ν Y →
    ∀ P Q, unitRegular (fun i j => W (X i) (Y j)) p P Q →
      M < P.parts.card ∨ M < Q.parts.card

theorem finite_failure {d e : ℕ}
    (hd : 0 < d) (he : 0 < e) (hx : Counts μ d) (hy : Counts ν e)
    (hw : ∀ x y, 0 ≤ W x y ∧ W x y ≤ 1)
    (hp : 0 < p.lo) (hs : 50*p.hi ≤ 1) (hM : 0 < M)
    (h : Blocked μ ν W (inflate p) M) (N : ℕ) :
    ∃ n ≥ N, d ∣ n ∧ e ∣ n ∧ ⌈p.b⁻¹⌉₊ ≤ n ∧ ∃ G : Fin n → Fin n → Bool,
      ∀ P Q : Finpartition (univ : Finset (Fin n)), P.IsEquipartition → Q.IsEquipartition →
        0 < P.parts.card → 0 < Q.parts.card → countOK G p P Q →
          M < P.parts.card ∨ M < Q.parts.card := by
  let ξ := min (1 : ℝ) (p.lo^4 / (100*(M:ℝ)^2))
  have hξ : 0 < ξ := by unfold ξ;positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (max (192/ξ^2)
    (max ((M:ℝ)*(2/p.lo+1)) (max (N:ℝ) (⌈p.b⁻¹⌉₊:ℝ))))
  let n := d*e*k
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast (Nat.le_mul_of_pos_left k (Nat.mul_pos hd he))
  obtain ⟨hbig,hh⟩ := max_lt_iff.mp (hk.trans_le hkn)
  obtain ⟨hn,hh'⟩ := max_lt_iff.mp hh
  obtain ⟨hN,hmin⟩ := max_lt_iff.mp hh'
  have hn₀ : ⌈p.b⁻¹⌉₊ ≤ n := by exact_mod_cast hmin.le
  have hb := hp.trans_le (params_bounds p).2.2.1.1
  have hn' := (Nat.ceil_pos.mpr (inv_pos.mpr hb)).trans_le hn₀
  have hd' : d ∣ n := dvd_mul_of_dvd_left (dvd_mul_right d e) k
  have he' : e ∣ n := dvd_mul_of_dvd_left (dvd_mul_left e d) k
  obtain ⟨X,hX⟩ := replicas hx hd'
  obtain ⟨Y,hY⟩ := replicas hy he'
  obtain ⟨G,hG⟩ := binary_approximation (fun i j => W (X i) (Y j)) (fun _ _ => hw _ _)
    hξ (min_le_left _ _) (by exact_mod_cast (show 1 ≤ n from hn')) (by
      rw [mul_comm];exact (div_lt_iff₀ (by positivity : 0 < ξ^2)).mp hbig)
  refine ⟨n,by exact_mod_cast hN.le,hd',he',hn₀,G,?_⟩
  intro P Q hP hQ hm hl hg
  by_cases hc : P.parts.card ≤ M ∧ Q.parts.card ≤ M
  · exact h n hn' X Y hX hY P Q (regular_lift hp hs hP hQ hm hl hc.1 hc.2 hn.le hG
      (min_le_right _ _) hg)
  exact (not_and_or.mp hc).imp lt_of_not_ge lt_of_not_ge

theorem lower_of_rect_kernel {d e : ℕ}
    (hd : 0 < d) (he : 0 < e) (hx : Counts μ d) (hy : Counts ν e)
    (hw : ∀ x y, 0 ≤ W x y ∧ W x y ≤ 1)
    (hp : 0 < p.lo) (hs : 50*p.hi ≤ 1) (hM : 0 < M)
    (h : Blocked μ ν W (inflate p) M) {k : ℕ} (hk : FiniteBound p k) : M < k := by
  obtain ⟨n,_,_,_,hn,G,hG⟩ := finite_failure hd he hx hy hw hp hs hM h 0
  obtain ⟨P,Q,hP,hQ,heq,hmin,hmax,hc⟩ := hk n hn G
  have hb := hp.trans_le (params_bounds p).2.2.1.1
  have hm := (Nat.ceil_pos.mpr (inv_pos.mpr hb)).trans_le hmin
  apply lt_of_lt_of_le _ (hmax.trans (min_le_left _ _))
  exact (hG P Q hP hQ hm (hm.trans_eq heq) hc).elim id (fun hl => hl.trans_eq heq.symm)

end Shores

#print axioms Shores.finite_failure
#print axioms Shores.lower_of_rect_kernel
end
end RegularityTowerHeight
