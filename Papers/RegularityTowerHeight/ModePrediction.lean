import Papers.RegularityTowerHeight.OppositeBits

/- v2 §3.1. Count disjoint marker masses to get an error independent of the word length. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y J : Type*} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
  {W : X × Y → ℝ} {a b ε : ℝ} {ℓ : ℕ}
  {T : WordTable J ℓ (1/2) (1/2)} {E : X → Prop} {d : X → J} {G : Fin ℓ → Y → Prop}

theorem count_markers (Q : SplitLaw ν) (hdis : ∀ y, ∑ k, flag (G k y) ≤ 1)
    (r : Q.Label → ℝ) (hr : ∀ j, 0 ≤ r j) :
    (∑ k, volume Q.weight (fun j => r j*event (Q.post j) (G k))) ≤ volume Q.weight r := by
  rw [← vol_sum]
  refine Q.prior.mono fun j => ?_
  rw [← mul_sum]
  refine mul_le_of_le_one_right (hr j) ?_
  unfold event
  rw [← vol_sum]
  exact ((Q.conditional j).mono hdis).trans_eq ((Q.conditional j).const _)

theorem local_mode (hm : Law μ) (Q : SplitLaw ν) (hw : Encodes W E G d T)
    (hg : ∀ k, event ν (G k) = 1/(3*ℓ)) (hdis : ∀ y, ∑ k, flag (G k y) ≤ 1)
    (ha : 0 < a) (he : ε < 1/2) (hl : 0 < ℓ) (hs : 6*(ℓ:ℝ)*a ≤ 1)
    {j : J} (hj : ∀ i, event μ (fun x => E x ∧ d x = i) ≤ event μ (fun x => E x ∧ d x = j)) :
    event μ (fun x => E x ∧ d x ≠ j) ≤
      8*(a+6*volume Q.weight (fun t => loss W a a ε μ (Q.post t))) := by
  have hc := sum_le_sum (s := univ) fun k _ => minority_charge hm Q hw ha he hl hs k (hg k)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at hc
  have hh := count_markers Q hdis (fun t => loss W a a ε μ (Q.post t))
    (by intro t;simp only [loss];split <;> norm_num)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < ℓ)
  linarith only [mode_error T E d hm hj,hc,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg ℓ)]

theorem mode_prediction [Fintype J] [Nonempty J] (P : SplitLaw μ) (Q : SplitLaw ν)
    (hw : Encodes W E G d T) (hg : ∀ k, event ν (G k) = 1/(3*ℓ))
    (hdis : ∀ y, ∑ k, flag (G k y) ≤ 1)
    (ha : 0 < a) (he : ε < 1/2) (hl : 0 < ℓ) (hs : 6*(ℓ:ℝ)*a ≤ 1)
    (hb : P.cost Q W a a ε ≤ b) :
    ∃ f : P.Label → J,
      (∀ i j, event (P.post i) (fun x => E x ∧ d x = j) ≤
        event (P.post i) (fun x => E x ∧ d x = f i)) ∧
      volume P.weight (fun i => event (P.post i) (fun x => E x ∧ d x ≠ f i)) ≤ 8*(a+6*b) := by
  choose f hf using fun i => most_frequent E d (P.post i)
  refine ⟨f,hf,(P.prior.mono (fun i =>
    local_mode (P.conditional i) Q hw hg hdis ha he hl hs (hf i))).trans ?_⟩
  rw [vol_smul,vol_add,P.prior.const,vol_smul]
  unfold SplitLaw.cost expense at hb
  linarith only [hb]
end V2

#print axioms V2.count_markers
#print axioms V2.local_mode
#print axioms V2.mode_prediction
end
end RegularityTowerHeight
