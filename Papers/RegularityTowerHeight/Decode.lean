import Papers.RegularityTowerHeight.InitialWords
import Papers.RegularityTowerHeight.SplitLaw

/- §3.1. Nearest codeword for the absolute error averaged over the opposite partition. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {Y J : Type*} [Fintype Y] [Fintype J] {n : ℕ}
    {ν : Y → ℝ}
    (Q : SplitLaw ν) (g : Fin n → Y → ℝ) (T : WordTable J n (1/2) (1/2))
    (c : Q.Label → ℝ)

def score (d : J) := ∑ k, volume Q.weight fun j =>
  volume (Q.post j) (g k) * |T.entry d k - c j|

omit [Fintype J] in
theorem score_nonneg (hg : ∀ k, Bounded (g k)) (d : J) : 0 ≤ score Q g T c d := by
  refine sum_nonneg fun k _ => sum_nonneg fun j _ => mul_nonneg (Q.prior.pos _) ?_
  exact mul_nonneg (volume_nonneg (Q.conditional j).pos (hg k)) (abs_nonneg _)

omit [Fintype J] in
theorem score_dist (hg : ∀ k, Bounded (g k))
    (hm : ∀ k, volume ν (g k) = 1/(3*n)) (d e : J) :
    (1/(3*(n:ℝ)))*∑ k, |T.entry d k - T.entry e k| ≤
      score Q g T c d + score Q g T c e := by
  unfold score
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← hm k,← Q.average (g k),← vol_add]
  unfold volume
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  dsimp only
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show |T.entry d k - T.entry e k| ≤
      |T.entry d k - c j| + |T.entry e k - c j| by
        rw [abs_sub_comm (T.entry e k) (c j)];exact abs_sub_le _ _ _)
      (volume_nonneg (Q.conditional j).pos (hg k))) (Q.prior.pos _)

theorem predict [Nonempty J] (hn : 0 < n) (hg : ∀ k, Bounded (g k))
    (hm : ∀ k, volume ν (g k) = 1/(3*n)) :
    ∃ d : J, ∀ e, (if e = d then (0:ℝ) else 1) ≤ 24 * score Q g T c e := by
  obtain ⟨d,_,hd⟩ := exists_min_image univ (score Q g T c) univ_nonempty
  refine ⟨d,fun e => ?_⟩
  split
  · exact mul_nonneg (by norm_num) (score_nonneg Q g T c hg e)
  next h =>
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hu := (mul_le_mul_of_nonneg_left (word_distance T h)
      (by positivity : 0 ≤ 1/(3*(n:ℝ)))).trans (score_dist Q g T c hg hm e d)
    rw [show 1/(3*(n:ℝ))*(n/4) = 1/12 by field_simp;ring] at hu
    linarith only [hu,hd e (mem_univ e)]

#print axioms score_dist
#print axioms predict
end
end RegularityTowerHeight
