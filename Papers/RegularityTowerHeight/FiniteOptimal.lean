import Papers.RegularityTowerHeight.WeightedOptimal
import Papers.RegularityTowerHeight.TenLift
import Papers.RegularityTowerHeight.DirectEdges
import Papers.RegularityTowerHeight.DrawOrder

/- Theorem 1.2. Apply the direct graph transfer at ten times each of the four parameters. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Shores
variable {p : Params} {M : ℕ}

theorem Obstruction.ten_forces (O : Obstruction (10*threshold p) (10*p.b) (10*p.ε) M) :
    Forces (uniform O.X) (uniform O.X) O.W (ten p) M := by
  intro P Q h
  have hu : (ten p).u ≤ 10*threshold p :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have hv : (ten p).v ≤ 10*threshold p :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  exact O.forces P Q ((P.cost_mono Q O.W hu hv le_rfl).trans h)

theorem ten_failure (hp : 0 < p.lo) (hs : 2*p.hi ≤ 1) (hM : 0 < M)
    (O : Obstruction (10*threshold p) (10*p.b) (10*p.ε) M) (N : ℕ) :
    ∃ n ≥ N, Fintype.card O.X ∣ n ∧ ⌈p.b⁻¹⌉₊ ≤ n ∧ ∃ G : Fin n → Fin n → Bool,
      ∀ P Q : Finpartition (univ : Finset (Fin n)), P.IsEquipartition → Q.IsEquipartition →
        0 < P.parts.card → 0 < Q.parts.card → countOK G p P Q →
          M < P.parts.card ∨ M < Q.parts.card := by
  obtain ⟨hu,hv,_,_⟩ := params_bounds p
  have h₁ : p.lo ≤ 1 := by linarith only [hu,hs,hp]
  obtain ⟨n,hn,hd,hn₀,_,hsize,hbig,_⟩ := draw_order hp h₁ hM (Fintype.card_pos (α := O.X))
    (max N ⌈p.b⁻¹⌉₊)
  obtain ⟨X,hX⟩ := replicas (uniform_counts O.X) hd
  have hξ : 0 < graphCut p.lo M := by unfold graphCut;positivity
  obtain ⟨G,hG⟩ := rectangular_draw (fun i j => O.W (X i,X j)) (fun i j => O.bounded _)
    hξ (by exact_mod_cast (show 1 ≤ n from hn₀)) hbig
  refine ⟨n,(le_max_left _ _).trans hn,hd,(le_max_right _ _).trans hn,G,?_⟩
  have hblocked := O.ten_forces.blocked O.bounded (by simp only [ten];linarith)
    (by simp only [ten];linarith)
  intro P Q hP hQ hm hl hg
  by_cases hc : P.parts.card ≤ M ∧ Q.parts.card ≤ M
  · exact hblocked n hn₀ X X hX hX P Q
      (ten_lift hp hs hP hQ hm hl hc.1 hc.2 hsize hG le_rfl hg)
  exact (not_and_or.mp hc).imp lt_of_not_ge lt_of_not_ge

theorem finite_lower (h : p.small (1/10^24)) {k : ℕ} (hk : FiniteBound p k) :
    1/10^35 * p.rate ≤ (lgStar k:ℝ) := by
  obtain ⟨O⟩ := scaled_obstruction h (t := 10) (by norm_num) le_rfl
  obtain ⟨n,_,_,hn,G,hG⟩ := ten_failure h.1 (by linarith only [h.2.1])
    (obstruction_pos h (t := 10) (by norm_num) le_rfl) O 0
  obtain ⟨P,Q,hP,hQ,heq,hmin,hmax,hc⟩ := hk n hn G
  have hb := h.1.trans_le (params_bounds p).2.2.1.1
  have hm := (Nat.ceil_pos.mpr (inv_pos.mpr hb)).trans_le hmin
  apply cutoff_rate h (t := 10) (by norm_num) le_rfl
  apply lt_of_lt_of_le _ (hmax.trans (min_le_left _ _))
  exact (hG P Q hP hQ hm (hm.trans_eq heq) hc).elim id (fun hl => hl.trans_eq heq.symm)

theorem finite_optimal : Optimal FiniteBound :=
  optimal_of_both finite_upper (fun _ hp _ hk => finite_lower hp hk)

universe i j
theorem independent : Shores.Independent.{i,j} := ⟨finite_optimal,weighted_optimal⟩
end V2

#print axioms V2.Obstruction.ten_forces
#print axioms V2.ten_failure
#print axioms V2.finite_lower
#print axioms V2.finite_optimal
#print axioms V2.independent
end
end RegularityTowerHeight
