import Papers.RegularityTowerHeight.ShoreCopies
import Papers.RegularityTowerHeight.TypeObstruction

/- §3. The very same finite type obstruction works for the two independent lower bounds. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace Shores
universe i j
variable {A B : Type*} [Fintype A] [Fintype B] {μ : A → ℝ} {ν : B → ℝ}
    {W : A × B → ℝ} {p q : Params} {M : ℕ}

def asSplit {n : ℕ} {J : Type} [Fintype J] {r : J → ℝ} {K : J → Fin n → ℝ}
    (h : Mixture r K) : SplitLaw (uniform (Fin n)) where
  Label := J
  weight := r
  post := K
  prior := h.law
  conditional := h.kernel
  marginal := h.marginal

theorem Forces.weighted {d e : ℕ} (h : Forces μ ν W q M) (hw : Bounded W)
    (hc : Counts μ d) (hd : 0 < d) (hc' : Counts ν e) (he : 0 < e)
    (hp : 0 < p.lo) (hu : p.u ≤ q.u) (hv : p.v ≤ q.v) (hb : p.b ≤ q.b) (hε : p.ε ≤ q.ε)
    {k : ℕ} (hk : KernelBound.{i,j} p k) : M < k := by
  obtain ⟨f,hf⟩ := replicas hc (dvd_mul_right d e)
  obtain ⟨g,hg⟩ := replicas hc' (dvd_mul_left e d)
  have hn := Nat.mul_pos hd he
  haveI : Nonempty (Fin (d*e)) := ⟨⟨0,hn⟩⟩
  let D := fun z : Fin (d*e) × Fin (d*e) => W (f z.1,g z.2)
  obtain ⟨J,L,fj,fl,r,s,K,T,hj,hl,hr,hs,ht⟩ := finite_tests hk
    (hp.trans_le (params_bounds p).1.1) (hp.trans_le (params_bounds p).2.1.1)
    (D := D) (fun z => hw (f z.1,g z.2))
  have hx := ((asSplit hr).cost_mono (asSplit hs) D hu hv hε).trans (ht.trans hb)
  rcases h.refined hn hf hg (asSplit hr) (asSplit hs) hx with hj' | hl'
  · exact lt_of_lt_of_le hj' hj
  · exact lt_of_lt_of_le hl' hl

theorem Forces.both {d e : ℕ} (h : Forces μ ν W (inflate p) M) (hw : Bounded W)
    (hc : Counts μ d) (hd : 0 < d) (hc' : Counts ν e) (he : 0 < e)
    (hp : 0 < p.lo) (hs : 50*p.hi ≤ 1) (hm : 0 < M) {k : ℕ}
    (hk : FiniteBound p k ∨ KernelBound.{i,j} p k) : M < k := by
  rcases hk with hf | hk
  · exact h.finite hw hc hd hc' he hp hs hm hf
  obtain ⟨hu,hv,hb,he'⟩ := params_bounds p
  refine h.weighted hw hc hd hc' he hp ?_ ?_ ?_ ?_ hk <;>
    simp only [inflate] <;> linarith [le_max_left p.u p.v,le_max_right p.u p.v]

end Shores

#print axioms Shores.Forces.weighted
#print axioms Shores.Forces.both
end
end RegularityTowerHeight
