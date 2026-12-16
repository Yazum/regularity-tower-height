import Papers.RegularityTowerHeight.OrdinaryUpper
import Papers.RegularityTowerHeight.BaseBounds
import Papers.RegularityTowerHeight.WindowLength

/- Dot P26-D01, U1–U5. Upper half of the classical theorem with the true
least universal bound, base-two iterated log and real power -9/2. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {ε δ : ℝ}

def upperConstant : ℝ := 22 * 8388609 * 24

theorem height_account {L N : ℕ} (hδ : 0 < δ) (hl : 12 ≤ Real.log (1/δ))
    (hn : 0 < N) (hL : 0 < L) (hN : δ^4 * N ≤ 8388609)
    (hL' : (L:ℝ) * Real.sqrt δ * Real.log (1/δ) ≤ 24) :
    ((N+4+3*(N*L)+3+11:ℕ):ℝ) * δ^4 * Real.sqrt δ * Real.log (1/δ) ≤ upperConstant := by
  have hlog : 0 ≤ Real.log (1/δ) := by linarith
  have ha : N+4+3*(N*L)+3+11 ≤ 22*(N*L) := by
    have ht := Nat.le_mul_of_pos_right N hL
    omega
  have hb : ((N+4+3*(N*L)+3+11:ℕ):ℝ) ≤ 22*((N:ℝ)*L) := by exact_mod_cast ha
  have hc := mul_le_mul_of_nonneg_right hb
    (by positivity : 0 ≤ δ^4 * Real.sqrt δ * Real.log (1/δ))
  have hd := mul_le_mul hN hL' (by positivity) (by norm_num)
  unfold upperConstant
  linarith only [hc,hd]

theorem small_scale_upper (hδ : 0 < δ) (h1 : δ ≤ 1/64)
    (hl : 12 ≤ Real.log (1/δ)) (he : 4*δ ≤ ε) :
    ∃ j : ℕ, Valid ε (tower j) ∧
      (j:ℝ) * δ^4 * Real.sqrt δ * Real.log (1/δ) ≤ upperConstant := by
  obtain ⟨L,r,hr,hL,hbal,hwin⟩ := choose_window hδ hl
  obtain ⟨N,hn,hN,hNu,hN'⟩ := choose_windows hδ (by linarith)
  obtain ⟨h5,hL',ht,hbin,hstep⟩ := base_bounds hδ (by linarith) hN hl hwin
  have hh := tower_mono (show N ≤ N+4+3*(N*L)+3 by omega)
  have hh' := tower_mono (show N ≤ N+4 by omega)
  refine ⟨N+4+3*(N*L)+3+11,?_,height_account hδ hl hn
    (lt_of_lt_of_le (by positivity) hL) hNu hwin⟩
  apply valid_of_mixed hδ (by linarith) he (h5.trans hh)
    (ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by positivity)))
  intro n hpos G inst
  haveI : Nonempty (Fin n) := ⟨⟨0,hpos⟩⟩
  exact U4 (adjacency_bounds G) (adjacency_swap G) hδ h1 hr hL hbal hn hN'
    (h5.trans hh') (hL'.trans hh') hbin hstep

def upperThreshold := min (1/64 : ℝ) (1/Real.exp 12)

theorem upperThreshold_pos : 0 < upperThreshold := by
  unfold upperThreshold
  positivity

theorem upperMain (he : 0 < ε) (hsmall : ε ≤ upperThreshold) :
    (lgStar (R ε he) : ℝ) ≤ (512*upperConstant) * scale ε := by
  have he' := hsmall.trans (min_le_left _ _)
  have he'' := hsmall.trans (min_le_right _ _)
  have hlog : 12 ≤ Real.log (1/ε) := by
    rw [← Real.exp_le_exp,Real.exp_log (by positivity : 0 < 1/ε)]
    rw [le_div_iff₀ he,mul_comm]
    exact (le_div_iff₀ (Real.exp_pos _)).mp he''
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ;positivity
  have hd : δ ≤ ε := by unfold δ;linarith
  have hl := Real.log_le_log (by positivity : 0 < 1/ε) (one_div_le_one_div_of_le hδ hd)
  obtain ⟨j,hj,hh⟩ := small_scale_upper hδ (hd.trans he') (hlog.trans hl)
    (show 4*δ ≤ ε by unfold δ;linarith)
  have hr : lgStar (R ε he) ≤ j := (lgStar_le_iff _ _).mpr ((valid_iff he _).mp hj)
  have hs : Real.sqrt ε = 2*Real.sqrt δ := by
    have ht : ε = 4*δ := by unfold δ;ring
    rw [ht,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  have ht : ε^4 * Real.sqrt ε = 512 * (δ^4 * Real.sqrt δ) := by
    rw [hs];unfold δ;ring
  have hp : 0 < Real.log (1/ε) := by linarith
  rw [scale_identity he,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),ht]
  have hprod := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hr)
    (by positivity : 0 ≤ 512 * (δ^4 * Real.sqrt δ) * Real.log (1/ε))
  have hprod' := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (j:ℝ)*δ^4*Real.sqrt δ)
  linarith only [hprod,hprod',hh]

theorem classical_upper :
    ∃ C e : ℝ, 0 < C ∧ 0 < e ∧ e < 1/2 ∧
      ∀ ε : ℝ, ∀ he : 0 < ε, ε ≤ e → (lgStar (R ε he) : ℝ) ≤ C * scale ε :=
  ⟨512*upperConstant,upperThreshold,by unfold upperConstant;norm_num,upperThreshold_pos,
    (min_le_left _ _).trans_lt (by norm_num),fun _ he h => upperMain he h⟩

#check classical_upper
#print axioms height_account
#print axioms small_scale_upper
#print axioms upperMain
#print axioms classical_upper
end
end RegularityTowerHeight
