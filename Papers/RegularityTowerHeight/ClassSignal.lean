import Papers.RegularityTowerHeight.SecondMoment
import Papers.RegularityTowerHeight.Overlap

/- v2 (3.11). Integrate the product mean over two independent class redraws. -/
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

theorem separate_draws (a : X → ℝ) (b : Y → ℝ) (F : X → ℝ) (G : Y → ℝ) :
    volume (tensor a b) (fun z => F z.1 * G z.2) = volume a F * volume b G := by
  rw [vol_product]
  simp only [vol_smul]
  simp only [volume,← mul_assoc,← sum_mul]

def classSignal (A : Selection P) (B : Selection Q)
    (W : X → Y → ℝ) (i : P.part.Label) (j : Q.part.Label) :=
  volume (tensor (A.atom i) (B.atom j)) (fun z => W z.1 z.2)

variable {u : ℝ}

omit [Fintype T] [Fintype V] in
theorem class_mean (hu : 0 ≤ u) (hp : 0 < p) (hq : 0 < q)
    (ha : UpperGroups A L f u p) (hb : UpperGroups B M g u q)
    (i : P.part.Label) (j : Q.part.Label) (x : X) (y : Y) :
    second A.reselect B.reselect L M (target f g (u^2) p q allSix) i j x y ≤
      10 * (u^2*p*q)^2 := by
  change volume (tensor (A.atom i) (B.atom j))
    (fun z => target f g (u^2) p q allSix ((L x,L z.1),(M y,M z.2))) ≤ _
  have hs (z : X × Y) := mul_le_mul_of_nonneg_left
    (product_charge f g (sq_nonneg u) hp hq (L x) (L z.1) (M y) (M z.2))
    (mul_nonneg (A.atom_pos i z.1) (B.atom_pos j z.2))
  refine (show _ ≤ volume (tensor (A.atom i) (B.atom j))
    (fun z => (u^2*p*q)^2 + (u^2*(p*q)^2)*(overlap f p (L x) (L z.1) *
      overlap g q (M y) (M z.2))) from sum_le_sum fun z _ => hs z).trans ?_
  rw [vol_add,vol_smul,separate_draws _ _ (fun z => overlap f p (L x) (L z))
    (fun z => overlap g q (M y) (M z))]
  have h₁ : volume (tensor (A.atom i) (B.atom j)) (fun _ => (u^2*p*q)^2) ≤ (u^2*p*q)^2 := by
    rw [volume,← sum_mul]
    apply mul_le_of_le_one_left (sq_nonneg _)
    simp only [tensor,Fintype.sum_prod_type,← mul_sum,← sum_mul]
    exact mul_le_one₀ (A.mass_range i).2 (B.mass_range j).1 (B.mass_range j).2
  have h₂ := mul_le_mul (overlap_mean f A L hp ha i x) (overlap_mean g B M hq hb j y)
    (sum_nonneg fun z _ => mul_nonneg (B.atom_pos j z) (overlap_pos g hq.le _ _)) (by positivity)
  refine le_trans (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ u^2*(p*q)^2 by positivity))) ?_
  exact le_of_eq (by ring)

theorem class_charge [NeZero s] (hl : SiteUniform P L) (hm : SiteUniform Q M)
    (hd : GoodTables f g D (u^2) p q r) (hu : 0 ≤ u) (hp : 0 < p) (hq : 0 < q)
    (ha : UpperGroups A L f u p) (hb : UpperGroups B M g u q) :
    charged A B U L M D f g (fun i j _ _ =>
      classSignal A B (fun x y => D.signal f g (L x) (M y)) i j) ≤
      10 * (u^2*p*q)^2 * selectedMass A B U + r :=
  two_signals A B U L M hl hm hd A.reselect B.reselect
    (fun i j x y _ _ => class_mean A B L M hu hp hq ha hb i j x y)
end V2

#print axioms V2.class_mean
#print axioms V2.class_charge
end
end RegularityTowerHeight
