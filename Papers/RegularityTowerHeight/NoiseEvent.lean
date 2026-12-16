import Papers.RegularityTowerHeight.SignedSignal

/- §3.3. Average unconditioned noise first over the row test and then over each column label. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {μ : X → ℝ} {ν : Y → ℝ} {E : X → Prop} {A : Y → Prop}
    (Z : X → Y → ℝ)

theorem event_mean (hm : Law μ) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (a : ℝ) (E : X → Prop) :
    a * event μ (fun x => E x ∧ a < f x) ≤ volume μ (fun x => flag (E x) * f x) := by
  rw [event,← vol_smul]
  refine hm.mono fun x => ?_
  by_cases h : E x
  · simp only [flag,h,true_and,if_true,one_mul]
    split
    next h' => rw [mul_one];exact h'.le
    next => rw [mul_zero];exact hf _
  · simp [flag,h]

theorem noise_failure (hm : Law μ) (hn : Law ν) (he : 0 < event μ E)
    (hz : ∀ x, E x → event ν (fun y => A y ∧ 1/4 < |Z x y|) ≤ (1/200)*event ν A) :
    event ν (fun y => A y ∧ 1/2 < noiseMass μ E Z y) ≤ (1/100)*event ν A := by
  have hp := given_law hm he
  have hh := event_mean hn (f := noiseMass μ E Z)
    (fun _ => (hp.event_bounds _).1) (1/2) A
  let F := fun y x => flag (A y) * flag (1/4 < |Z x y|)
  have ht (y : Y) : flag (A y) * noiseMass μ E Z y = volume (givenEvent μ E) (F y) :=
    (vol_smul _ _ _).symm
  simp_rw [ht] at hh
  rw [vol_comm ν (givenEvent μ E) F] at hh
  have hu : volume (givenEvent μ E) (fun x => volume ν (fun y => F y x)) ≤
      (1/200)*event ν A := by
    refine le_trans (hp.mono_support ?_) (hp.const _).le
    intro x hx
    have hj := hz x (given_support hx)
    simp only [event,flag_and] at hj
    exact hj
  linarith only [hh,hu]

theorem noise_failure_labels (hm : Law μ) (hn : Law ν) (L : Y → J)
    (R : J → X → Prop) (good : J → Prop)
    (he : ∀ k, good k → 0 < event μ (R k))
    (hz : ∀ k x, R k x →
      event ν (fun y => (A y ∧ L y = k) ∧ 1/4 < |Z x y|) ≤
        (1/200) * event ν (fun y => A y ∧ L y = k)) :
    event ν (fun y => A y ∧ good (L y) ∧ 1/2 < noiseMass μ (R (L y)) Z y) ≤
      (1/100)*event ν A := by
  rw [← event_by_label ν _ L,← event_by_label ν A L,mul_sum]
  refine sum_le_sum fun k _ => ?_
  by_cases hk : good k
  · refine (hn.event_mono ?_).trans
      (noise_failure Z hm hn (he k hk) (A := fun y => A y ∧ L y = k) (hz k))
    intro y hy
    exact ⟨⟨hy.1.1,hy.2⟩,by rw [← hy.2];exact hy.1.2.2⟩
  have he' (y : Y) :
      ¬((A y ∧ good (L y) ∧ 1/2 < noiseMass μ (R (L y)) Z y) ∧ L y = k) :=
    fun hy => hk (hy.2 ▸ hy.1.2.1)
  refine le_trans (b := (0:ℝ)) ?_ (mul_nonneg (by norm_num) (hn.event_bounds _).1)
  simp only [event,volume,flag,if_neg (he' _),mul_zero,sum_const_zero,le_refl]

#print axioms event_mean
#print axioms noise_failure
#print axioms noise_failure_labels
end
end RegularityTowerHeight
