import Papers.RegularityTowerHeight.Clipping
import Papers.RegularityTowerHeight.RegularDetection
import Papers.RegularityTowerHeight.SignedStudy

/- v2 §3.4. A selected active point certifies a positive test with signal one on its support. -/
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
variable (f : T → H) (g : V → K) (W Z : X × Y → ℝ) (R : SignFlips Q) {ε : ℝ}

structure SwingData (P : SitePrediction μ (Fin s)) (U : Fin s → Fin s → Prop)
    (M : Y → V) (S W Z : X × Y → ℝ) (R : SignFlips Q) (ε : ℝ) : Prop where
  label : ∀ t y, M (R.flip t y) = M y
  body : ∀ t y, Q.body (R.flip t y) ↔ Q.body y
  other : ∀ t x y, P.body x → Q.body y → U (P.site x) (Q.site y) → t ≠ P.site x →
    W (x,R.flip t y) = W (x,y)
  change : ∀ z y, Q.body y → U z (Q.site y) →
    (∀ x, P.atSite z x → W (x,y) - W (x,R.flip z y) = swing (Z (x,y)) (20*ε*S (x,y))) ∨
    (∀ x, P.atSite z x → W (x,R.flip z y) - W (x,y) = swing (Z (x,y)) (20*ε*S (x,y)))

theorem signal_bit (x : T) (y : V) : D.signal f g x y = 0 ∨ D.signal f g x y = 1 := by
  unfold Tables.signal bit
  split_ifs <;> norm_num

theorem row_support (i : P.part.Label) (h : H) (k : K) (x : X)
    (hx : rowTest A L f D i h k x ≠ 0) :
    P.slice i x ∧ f (L x) = h ∧ bit (D.P (L x,k)) = 1 := by
  have hs := (A.atom_support (left_ne_zero_of_mul (left_ne_zero_of_mul hx))).2
  refine ⟨hs,?_,?_⟩
  · by_contra hn
    simp [rowTest,probe,flag,hn] at hx
  have hp : bit (D.P (L x,k)) ≠ 0 := right_ne_zero_of_mul hx
  cases h : D.P (L x,k) <;> simp [bit,h] at hp ⊢

omit [Fintype Y] in
theorem active_probe (i : P.part.Label) (x : X) (y : Y)
    (hx : A.atom i x ≠ 0) (ht : D.signal f g (L x) (M y) ≠ 0) :
    let u := rowTest A L f D i (f (L x)) (g (M y))
    0 < (∑ z, u z) ∧ ∀ z, u z ≠ 0 → P.slice i z ∧ D.signal f g (L z) (M y) = 1 := by
  have hd : bit (D.D (f (L x),g (M y))) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
  have hp : bit (D.P (L x,g (M y))) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
  have hq : bit (D.Q (f (L x),M y)) ≠ 0 := right_ne_zero_of_mul ht
  constructor
  · refine lt_of_lt_of_le ?_ (single_le_sum (s := univ) (f := rowTest A L f D i
      (f (L x)) (g (M y))) (fun z _ => (probe_range A (fun z => f (L z)) i
        (f (L x)) (fun z => bit (D.P (L z,g (M y)))) (fun _ => bounded_bit _) z).1)
        (mem_univ x))
    simpa [rowTest,probe,flag] using mul_pos ((A.atom_pos i x).lt_of_ne (Ne.symm hx))
      ((bounded_bit _).1.lt_of_ne (Ne.symm hp))
  intro z hz
  obtain ⟨hz',he,ho⟩ := row_support A L D f i _ _ z hz
  refine ⟨hz',(signal_bit D f g _ _).resolve_left ?_⟩
  rw [Tables.signal,he,ho]
  exact mul_ne_zero (mul_ne_zero hd one_ne_zero) hq
end V2

#print axioms V2.signal_bit
#print axioms V2.row_support
#print axioms V2.active_probe
end
end RegularityTowerHeight
