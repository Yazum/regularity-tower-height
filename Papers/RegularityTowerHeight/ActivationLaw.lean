import Papers.RegularityTowerHeight.Activation
import Papers.RegularityTowerHeight.GroupProbe

/- v2 (3.8). Exact unnormalized factorization given the two classes and old labels. -/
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

def rowTest (A : Selection P) (L : X → T) (f : T → H) (D : Tables T V H K)
    (i : P.part.Label) (h : H) (k : K) :=
  probe (A.atom i) (fun x => f (L x)) (fun x => bit (D.P (L x,k))) h

def colTest (B : Selection Q) (M : Y → V) (g : V → K) (D : Tables T V H K)
    (j : Q.part.Label) (h : H) (k : K) :=
  probe (B.atom j) (fun y => g (M y)) (fun y => bit (D.Q (h,M y))) k

def rowSize (A : Selection P) (L : X → T) (f : T → H) (D : Tables T V H K)
    (i : P.part.Label) (h : H) (k : K) := ∑ x, rowTest A L f D i h k x

def colSize (B : Selection Q) (M : Y → V) (g : V → K) (D : Tables T V H K)
    (j : Q.part.Label) (h : H) (k : K) := ∑ y, colTest B M g D j h k y

def charged (D : Tables T V H K) (f : T → H) (g : V → K)
    (F : P.part.Label → Q.part.Label → X → Y → ℝ) :=
  study A B U (fun i j x y => D.signal f g (L x) (M y) * F i j x y)

omit [Fintype T] [Fintype V] in
theorem local_law [Fintype H] [Fintype K] (i : P.part.Label) (j : Q.part.Label)
    (D : Tables T V H K) (f : T → H) (g : V → K) (F : X → Y → ℝ) :
    volume (tensor (A.atom i) (B.atom j))
        (fun z => D.signal f g (L z.1) (M z.2) * F z.1 z.2) =
      ∑ h, ∑ k, bit (D.D (h,k)) * volume (tensor (rowTest A L f D i h k)
        (colTest B M g D j h k)) (fun z => F z.1 z.2) := by
  have hi (h k) :
      bit (D.D (h,k)) * volume (tensor (rowTest A L f D i h k)
        (colTest B M g D j h k)) (fun z => F z.1 z.2) =
      volume (tensor (A.atom i) (B.atom j)) (fun z =>
        flag (f (L z.1) = h) * (flag (g (M z.2) = k) *
          (bit (D.D (h,k))*bit (D.P (L z.1,k))*bit (D.Q (h,M z.2))*F z.1 z.2))) := by
    rw [← vol_smul]
    refine sum_congr rfl fun z _ => ?_
    simp only [tensor,rowTest,colTest,probe]
    ring
  simp_rw [hi,← vol_sum]
  exact congrArg _ (funext fun z => by simp [flag,Tables.signal])
end V2

#print axioms V2.local_law
end
end RegularityTowerHeight
