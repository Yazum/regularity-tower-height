import Papers.RegularityTowerHeight.CancelTests
import Papers.RegularityTowerHeight.SignalProducts

/- v2 (3.10)–(3.11). Apply the two-copy estimate to arbitrary admissible second draws. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y T V H K : Type*} [Fintype X] [Fintype Y] [Fintype T] [Fintype V]
    {s : ℕ} {μ : X → ℝ} {ν : Y → ℝ}
    {P : SitePrediction μ (Fin s)} {Q : SitePrediction ν (Fin s)}
    (A : Selection P) (B : Selection Q) (U : Fin s → Fin s → Prop)
    (L : X → T) (M : Y → V) {f : T → H} {g : V → K}
    {D : Tables T V H K} {d p q r : ℝ}

omit [Fintype T] [Fintype V] in
theorem signal_pos (f : T → H) (g : V → K) (D : Tables T V H K) (x : T) (y : V) :
    0 ≤ D.signal f g x y :=
  mul_nonneg (mul_nonneg (bounded_bit _).1 (bounded_bit _).1) (bounded_bit _).1

theorem two_signals [NeZero s] (hl : SiteUniform P L) (hm : SiteUniform Q M)
    (hd : GoodTables f g D d p q r) (R : Redraw A) (S : Redraw B)
    {c : ℝ} (hc : ∀ i j x y, A.atom i x ≠ 0 → B.atom j y ≠ 0 →
      second R S L M (target f g d p q allSix) i j x y ≤ c) :
    charged A B U L M D f g (fun i j x y =>
      volume (tensor (R.kernel i x) (S.kernel j y)) (fun z => D.signal f g (L z.1) (M z.2))) ≤
      c * selectedMass A B U + r := by
  have h := (abs_le.mp (estimate_second U R S L M hl hm _ (hd allSix))).2
  have k : study A B U (second R S L M (target f g d p q allSix)) ≤ c * selectedMass A B U := by
    rw [← study_const]
    exact study_mono A B U (fun i j x y hx hy _ => hc i j x y hx hy)
  unfold second at h
  simp only [product_signals,vol_sub,vol_smul,study_sub] at h
  unfold second at k
  unfold charged
  exact le_trans (sub_le_iff_le_add'.mp h) (add_le_add k le_rfl)
end V2

#print axioms V2.signal_pos
#print axioms V2.two_signals
end
end RegularityTowerHeight
