import Papers.RegularityTowerHeight.BlockTransfer

/- §5.2. Common and independent obstructions stated entirely on the original finite types. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace Shores
variable {A B : Type*} [Fintype A] [Fintype B] {μ : A → ℝ} {ν : B → ℝ}
    {W : A × B → ℝ} {p : Params} {M : ℕ}

def Forces (μ : A → ℝ) (ν : B → ℝ) (W : A × B → ℝ) (p : Params) (M : ℕ) :=
  ∀ P : SplitLaw μ, ∀ Q : SplitLaw ν, P.cost Q W p.u p.v p.ε ≤ p.b →
    M < P.count ∨ M < Q.count

def ForcesCommon (μ : A → ℝ) (W : A × A → ℝ) (δ : ℝ) (M : ℕ) :=
  ∀ P : SplitLaw μ, P.cost P W δ δ δ ≤ δ → M < P.count

theorem Forces.refined (h : Forces μ ν W p M) {n : ℕ} (hn : 0 < n)
    {f : Fin n → A} {g : Fin n → B} (hf : HasLaw μ f) (hg : HasLaw ν g)
    (P Q : SplitLaw (uniform (Fin n)))
    (hp : P.cost Q (fun z => W (f z.1,g z.2)) p.u p.v p.ε ≤ p.b) :
    M < P.count ∨ M < Q.count := by
  rw [← hf.image_unif hn,← hg.image_unif hn] at h
  exact h (P.image f) (Q.image g) ((P.cost_image Q f g W _ _ _).trans hp)

theorem partition_count {n : ℕ} (P : Cells (Fin n)) (hn : 0 < n) :
    (partitionLaw P hn).count = P.parts.card := Fintype.card_coe _

theorem Forces.blocked (h : Forces μ ν W p M) (hw : Bounded W)
    (hu : 0 < p.u) (hv : 0 < p.v) : Blocked μ ν (fun x y => W (x,y)) p M := by
  intro n hn f g hf hg P Q hr
  have hc := partition_cost (D := fun i j => W (f i,g j)) hn (fun i j => hw (f i,g j)) hu hv hr
  simpa only [partition_count] using
    h.refined hn hf hg (partitionLaw P hn) (partitionLaw Q hn) hc

theorem ForcesCommon.obstruction {V : A × A → ℝ} {δ : ℝ}
    (h : ForcesCommon μ V δ M) (hw : Bounded V) (hd : 0 < δ) :
    Obstruction μ (fun x y => V (x,y)) δ M := by
  intro n hn f hf P hr
  rw [← hf.image_unif hn] at h
  have hc := partition_cost (p := equalParams δ) (P := P) (Q := P)
    (D := fun i j => V (f i,f j)) hn (fun i j => hw (f i,f j)) hd hd hr
  let Q := partitionLaw P hn
  rw [← partition_count P hn]
  exact h (Q.image f) ((Q.cost_image Q f f V _ _ _).trans hc)

theorem ForcesCommon.finite {V : A × A → ℝ} {δ : ℝ} {d : ℕ}
    (h : ForcesCommon μ V (50 * δ) M) (hw : Bounded V) (hs : ∀ z, V z.swap = V z)
    (hc : Counts μ d) (hd : 0 < d) (hm : 0 < M) (he : 0 < δ) (he' : 50*δ ≤ 1) :
    M < R δ he :=
  lower_of_kernel (W := fun a b => V (a,b)) hd hc (fun a b => (hs (a,b)).symm) (fun a b => hw (a,b))
    he he' hm (h.obstruction hw (by positivity))

theorem Forces.finite {d e : ℕ} (h : Forces μ ν W (inflate p) M) (hw : Bounded W)
    (hc : Counts μ d) (hd : 0 < d) (hc' : Counts ν e) (he : 0 < e)
    (hp : 0 < p.lo) (hs : 50*p.hi ≤ 1) (hm : 0 < M) {k : ℕ}
    (hk : FiniteBound p k) : M < k := by
  have hu := (hp.trans_le (params_bounds p).1.1).trans_le (le_max_left p.u p.v)
  have hv : 0 < (inflate p).u := by simp only [inflate];positivity
  exact lower_of_rect_kernel (W := fun a b => W (a,b)) hd he hc hc' (fun a b => hw (a,b)) hp hs hm
    (h.blocked hw hv hv) hk

end Shores

#print axioms Shores.Forces.refined
#print axioms Shores.ForcesCommon.finite
#print axioms Shores.Forces.finite
end
end RegularityTowerHeight
