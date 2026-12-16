import Papers.RegularityTowerHeight.BitError
import Papers.RegularityTowerHeight.Decode

/- §3.1, lem:init. Multiply the conditional error by the body mass. Opposite labels may use all coordinates. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J] [Nonempty J]
    {n : ℕ} {μ : X → ℝ} {ν : Y → ℝ} {W : X × Y → ℝ}
    {r : X → ℝ} {g : Fin n → Y → ℝ}
    (Q : SplitLaw ν) (T : WordTable J n (1/2) (1/2)) (d : X → J)

def wrong (r : X → ℝ) (d : X → J) (e : J) (x : X) :=
  r x * (if d x = e then (0:ℝ) else 1)

theorem predict_class (hn : 0 < n) (hμ : Law μ)
    (hr : Bounded r) (hg : ∀ k, Bounded (g k)) (hm : ∀ k, volume ν (g k) = 1/(3*n))
    (hw : ∀ k x y, r x ≠ 0 → g k y ≠ 0 → W (x,y) = T.entry (d x) k)
    {a ε : ℝ} (hW : Bounded W) (ha : 0 ≤ a) (he : 0 ≤ ε) :
    ∃ e : J, volume μ (wrong r d e) ≤ 48 * n *
      (volume Q.weight (fun j => loss W a a ε μ (Q.post j)) + max a ε) := by
  choose c hc ht using fun j => local_certificate hμ (Q.conditional j) hW ha he
  let b := fun j => loss W a a ε μ (Q.post j) + max a ε
  let F := fun (k : Fin n) (x : X) (j : Q.Label) => r x * (volume (Q.post j) (g k) * |T.entry (d x) k - c j|)
  have hbit (k : Fin n) (j : Q.Label) : volume μ (fun x => F k x j) ≤ 2*b j := by
    have hf (x : X) : T.entry (d x) k = 0 ∨ T.entry (d x) k = 1 := by
      unfold WordTable.entry
      split <;> simp
    exact bit_error hr (hg k) hf (hw k) (hc j) (ht j)
  have hsum (k : Fin n) :
      volume μ (fun x => volume Q.weight (F k x)) ≤ 2*volume Q.weight b := by
    rw [vol_comm,← vol_smul]
    exact Q.prior.mono (hbit k)
  obtain ⟨e,he'⟩ := predict Q g T c hn hg hm
  refine ⟨e,(hμ.mono (g := fun x => 24 * ∑ k, volume Q.weight (F k x)) ?_).trans ?_⟩
  · intro x
    refine (mul_le_mul_of_nonneg_left (he' (d x)) (hr x).1).trans_eq ?_
    rw [mul_left_comm,score,mul_sum]
    exact congrArg (fun z : ℝ => 24*z)
      (sum_congr rfl fun k _ => (vol_smul _ _ _).symm)
  rw [vol_smul,vol_sum μ (fun k x => volume Q.weight (F k x))]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun k _ => hsum k))
    (by norm_num : (0:ℝ) ≤ 24)).trans_eq ?_
  unfold b
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,vol_add,Q.prior.const]
  ring

theorem initial_prediction (hn : 0 < n) (P : SplitLaw μ)
    (hr : Bounded r) (hg : ∀ k, Bounded (g k)) (hm : ∀ k, volume ν (g k) = 1/(3*n))
    (hw : ∀ k x y, r x ≠ 0 → g k y ≠ 0 → W (x,y) = T.entry (d x) k)
    {a ε b : ℝ} (hW : Bounded W) (ha : 0 ≤ a) (he : 0 ≤ ε) (hb : P.cost Q W a a ε ≤ b) :
    ∃ e : P.Label → J,
      volume P.weight (fun i => volume (P.post i) (wrong r d (e i))) ≤
        48*n*(b+max a ε) := by
  choose e h using fun i =>
    predict_class Q T d hn (P.conditional i) hr hg hm hw hW ha he
  refine ⟨e,(P.prior.mono h).trans ?_⟩
  rw [vol_smul,vol_add,P.prior.const]
  exact mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) (by positivity)

#print axioms predict_class
#print axioms initial_prediction
end
end RegularityTowerHeight
