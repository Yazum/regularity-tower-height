import Papers.RegularityTowerHeight.ProbeLaw
import Papers.RegularityTowerHeight.DetectionEvent
import Papers.RegularityTowerHeight.ProbeTail

/- v2 (3.12). Disintegrate the activation measure before using regularity. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y T V H K : Type*} [Fintype X] [Fintype Y]
    {s : ℕ} {μ : X → ℝ} {ν : Y → ℝ}
    {P : SitePrediction μ (Fin s)} {Q : SitePrediction ν (Fin s)}
    (A : Selection P) (B : Selection Q) (U : Fin s → Fin s → Prop)
    (L : X → T) (M : Y → V) {f : T → H} {g : V → K}
    (D : Tables T V H K)
variable (f : T → H) (g : V → K) (W : X × Y → ℝ) {a ε : ℝ}

def detection (W : X × Y → ℝ) (ε : ℝ) (i : P.part.Label) (x : X) (y : Y) :=
  detects (rowTest A L f D i (f (L x)) (g (M y))) W ε P i y

theorem conditional_allow (ha : 0 < a) (ht : a ≤ P.threshold) (he : 0 ≤ ε)
    (i : P.part.Label) (j : Q.part.Label) (h : H) (k : K) :
    volume (tensor (rowTest A L f D i h k) (colTest B M g D j h k))
        (fun z => flag (detects (rowTest A L f D i h k) W ε P i z.2)) ≤
      volume (tensor (rowTest A L f D i h k) (colTest B M g D j h k))
        (fun _ => flag (badClasses P Q W a ε i j) +
          a*(rowSize A L f D i h k)⁻¹ + (4*a)*(colSize B M g D j h k)⁻¹) := by
  have hr : ∀ x, 0 ≤ rowTest A L f D i h k x ∧ rowTest A L f D i h k x ≤ P.part.post i x :=
    probe_range A (fun x => f (L x)) i h (fun x => bit (D.P (L x,k))) (fun _ => bounded_bit _)
  have hc : ∀ y, 0 ≤ colTest B M g D j h k y ∧ colTest B M g D j h k y ≤ Q.part.post j y :=
    probe_range B (fun y => g (M y)) j k (fun y => bit (D.Q (h,M y))) (fun _ => bounded_bit _)
  refine probe_allow (fun x => (hr x).1) hc ha _ _ ?_
  intro hz hs hv
  have hi := probe_valid A (fun x => f (L x)) i h (fun x => bit (D.P (L x,k))) (ha.trans_le hs)
  have hj := probe_valid B (fun y => g (M y)) j k (fun y => bit (D.Q (h,M y))) hv
  have hg : Room W a a ε (P.part.post i) (Q.part.post j) :=
    Classical.byContradiction fun h' => hz ⟨hi,hj,h'⟩
  exact detecting_columns hg (Q.part.conditional j) ha he ⟨hr,hs⟩ (slice_sub ht i hi)

theorem regular_allow [Fintype H] [Fintype K] (ha : 0 < a) (ht : a ≤ P.threshold)
    (he : 0 ≤ ε) :
    charged A B U L M D f g (fun i _ x y => flag (detection A L M D f g W ε i x y)) ≤
      charged A B U L M D f g (fun i j _ _ => flag (badClasses P Q W a ε i j)) +
      a * charged A B U L M D f g (fun i _ => inverseRow A L M D f g i) +
      4*a * charged A B U L M D f g (fun _ j => inverseCol B L M D f g j) := by
  have hs := compare_probes A B U L M D f g
    (fun i _ h k _ y => flag (detects (rowTest A L f D i h k) W ε P i y))
    (fun i j h k _ _ => flag (badClasses P Q W a ε i j) +
      a*(rowSize A L f D i h k)⁻¹ + (4*a)*(colSize B M g D j h k)⁻¹)
    (conditional_allow A B L M D f g W ha ht he)
  simp only [charged,mul_add,mul_left_comm (D.signal _ _ _ _) a,
    mul_left_comm (D.signal _ _ _ _) (4*a),study_add,study_smul] at hs
  exact hs
end V2

#print axioms V2.conditional_allow
#print axioms V2.regular_allow
end
end RegularityTowerHeight
