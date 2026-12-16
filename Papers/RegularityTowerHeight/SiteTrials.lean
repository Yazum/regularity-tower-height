import Papers.RegularityTowerHeight.SiteSampling
import Papers.RegularityTowerHeight.Draw

/- §3.4. Simultaneous centered error estimates in both signs, for every use, row, column and cut. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical

abbrev Lines (J : Type*) (s : ℕ) := J × Bool × Bool × Fin s
abbrev Rects (J : Type*) (s : ℕ) := J × Bool × Finset (Fin s) × Finset (Fin s)
abbrev Trials (J : Type*) (s : ℕ) := Lines J s ⊕ Rects J s

variable {J Ω : Type*} {s : ℕ}

def trialSet : Trials J s → Finset (Cell s) :=
  Sum.elim (fun j => if j.2.2.1 then {j.2.2.2} ×ˢ univ else univ ×ˢ {j.2.2.2})
    (fun j => j.2.2.1 ×ˢ j.2.2.2)

def trialSign : Trials J s → ℝ :=
  Sum.elim (fun j => if j.2.1 then 1 else -1) (fun j => if j.2.1 then 1 else -1)

def trialUse : Trials J s → J := Sum.elim Prod.fst Prod.fst

theorem trial_size (j : Trials J s) : (trialSet j).card ≤ thresholdSize s j := by
  rcases j with ⟨_,_,b,i⟩ | ⟨_,_,A,B⟩
  · cases b <;> simp [trialSet,thresholdSize]
  · simp only [trialSet,thresholdSize,Sum.elim_inr,card_product,sq]
    exact Nat.mul_le_mul (by simpa using card_le_univ A) (by simpa using card_le_univ B)

theorem sign_abs (j : Trials J s) : |trialSign j| = 1 := by
  rcases j with ⟨_,b,_,_⟩ | ⟨_,b,_,_⟩ <;> cases b <;> simp [trialSign]

structure SiteErrors (D : Cell s → ℝ) (ξ : ℝ) : Prop where
  row : ∀ i, |∑ j, D (i,j)| ≤ ξ / 4 * s
  col : ∀ j, |∑ i, D (i,j)| ≤ ξ / 4 * s
  cut : ∀ A B : Finset (Fin s), |∑ i ∈ A, ∑ j ∈ B, D (i,j)| ≤ ξ / 4 * (s:ℝ)^2

theorem signed_trial {ξ : ℝ} (D : J → Cell s → ℝ)
    (h : ∀ j : Trials J s, ∑ i ∈ trialSet j, trialSign j * D (trialUse j) i <
      ξ/4 * thresholdSize s j) (j : J) : SiteErrors (D j) ξ := by
  constructor
  · intro i
    have h1 := h (.inl (j,true,true,i))
    have h2 := h (.inl (j,false,true,i))
    simp [trialSet,trialSign,trialUse,thresholdSize] at h1 h2
    rw [abs_le]
    constructor <;> linarith only [h1,h2]
  · intro i
    have h1 := h (.inl (j,true,false,i))
    have h2 := h (.inl (j,false,false,i))
    simp [trialSet,trialSign,trialUse,thresholdSize] at h1 h2
    rw [abs_le]
    constructor <;> linarith only [h1,h2]
  · intro A B
    have h1 := h (.inr (j,true,A,B))
    have h2 := h (.inr (j,false,A,B))
    simp [trialSet,trialSign,trialUse,thresholdSize,sum_product] at h1 h2
    rw [abs_le]
    constructor <;> linarith only [h1,h2]

theorem sample_sites [Fintype J] [Fintype Ω] {w : Ω → ℝ} {ξ : ℝ}
    (h : SiteBudget s ξ) (hj : Fintype.card J ≤ s) (hw : Law w)
    (f : J → Cell s → Ω → ℝ) (hf : ∀ j i b, |f j i b| ≤ 1)
    (hc : ∀ j i, volume w (f j i) = 0) :
    ∃ a : Cell s → Ω, ∀ j, SiteErrors (fun i => f j i (a i)) ξ := by
  have ha : Fintype.card (Lines J s) ≤ 4*s^2 := by
    simp only [Lines,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ hj).trans_eq (by ring)
  have hb : Fintype.card (Rects J s) ≤ 2*s*(2^s*2^s) := by
    simp only [Rects,Fintype.card_prod,Fintype.card_bool,Fintype.card_finset,Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ hj).trans_eq (by ring)
  let F := fun (j : Trials J s) i b => trialSign j * f (trialUse j) i b
  have h0 (j i) : volume w (F j i) = 0 := by
    unfold F
    rw [vol_smul,hc,mul_zero]
  have h1 (j i b) : |F j i b| ≤ 1 := by
    unfold F
    rw [abs_mul,sign_abs,one_mul]
    exact hf _ _ _
  obtain ⟨a,he⟩ := h.sample hw trialSet trial_size ha hb F h1 h0
  exact ⟨a,signed_trial (fun j i => f j i (a i)) he⟩

#print axioms trial_size
#print axioms signed_trial
#print axioms sample_sites
end
end RegularityTowerHeight
