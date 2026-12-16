import Papers.RegularityTowerHeight.ChooseThree

/- v2 Lemma 3.1. Ordinary levels with the full pair of labels, and reset levels with two constant tables. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {θ p q : ℝ} {n N : ℕ}

theorem ordinary_tables (h : Small θ) (hn : 1 ≤ θ^1000*n) (hN : N = nextSize θ n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ∃ T : Tables (Fin n × Fin N) (Fin n × Fin N) (Fin n) (Fin n),
      GoodTables Prod.fst Prod.fst T (q^2) p p (θ^80) := by
  have hn' : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith only [(h.thick hn).2])
  have hm : n ≤ N := by rw [hN];exact h.increase hn
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero N := ⟨by omega⟩
  refine choose_three (L := n) (K := n*N) h hn uniform_fst uniform_fst
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (sq_nonneg _) (by nlinarith) hp hp' hp hp'
  · simp
  · simp
  · rw [← hN]
    exact Nat.le_mul_of_pos_right _ (by omega)
  · simp
  · simp
  · rw [hN]
  · simp
  · simp only [Fintype.card_prod,Fintype.card_fin]
    exact le_of_eq (by ring)
  · simp

theorem fixed_ones {X Y I : Type*} (read : X × Y → I) (b : Choices) (z : Copies X Y) :
    readPair read b (fun _ => true) z = 1 ∧ readMean read 1 b z = 1 := by
  simp [readPair,readMean,sampled,pairMean,bit]

theorem reset_tables (h : Small θ) (hn : 1 ≤ θ^1000*n) (hN : N = nextSize θ n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ P : Fin N × Fin n → Bool,
      GoodTables (fun _ : Fin N => ()) id
        (⟨fun _ => true,P,fun _ => true⟩ : Tables (Fin N) (Fin n) Unit (Fin n))
          1 p 1 (θ^80) := by
  have hn' : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith only [(h.thick hn).2])
  have hm : n ≤ N := by rw [hN];exact h.increase hn
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero N := ⟨by omega⟩
  have hx : Fintype.card (Fin N) ≤ N := by simp
  have hy : Fintype.card (Fin n) ≤ N := by simpa using hm
  have hk : N ≤ n*nextSize θ n := by rw [← hN];exact Nat.le_mul_of_pos_left _ hn'
  have hd : n*N ≤ Fintype.card (Fin N × Fin n) := by simp [mul_comm]
  have hr : BalancedRead (row id : Fin N × Fin n → Fin N × Fin n) :=
    uniform_id.read uniform_id
  obtain ⟨P,hu⟩ := fix_factor h hn hx hy hk hd hr hp hp' (fun m => m.2.1)
    (fun _ _ => 1) (fun _ _ => ⟨zero_le_one,le_rfl⟩)
  refine ⟨P,fun m μ ν hμ hν => ?_⟩
  have ht : accuracy θ ≤ θ^80 := by unfold accuracy;linarith only [pow_pos h.pos 80]
  have h1 {X Y I : Type} (r : X × Y → I) (b : Choices) (z : Copies X Y) :=
    (fixed_ones r b z).1
  have h2 {X Y I : Type} (r : X × Y → I) (b : Choices) (z : Copies X Y) :=
    (fixed_ones r b z).2
  simpa only [Tables.product,target,h1,h2,one_mul,mul_one] using (hu m μ ν hμ hν).trans ht
end V2

#print axioms V2.ordinary_tables
#print axioms V2.reset_tables
end
end RegularityTowerHeight
