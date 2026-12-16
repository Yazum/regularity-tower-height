import Papers.RegularityTowerHeight.Tables

/- v2 Lemma 3.1. Reveal D first, then expose P and Q successively, distributing the absolute error. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  {f : X → A} {g : Y → B} {d p q θ : ℝ} {n K L : ℕ}

theorem triple_error {Z : Type*} [Fintype Z] (μ : Z → ℝ)
    (x y z x' y' z' : Z → ℝ) {r : ℝ}
    (hd : |volume μ (fun i => (y' i*z' i)*(x i - x' i))| ≤ 9*r)
    (hp : |volume μ (fun i => (x i*z' i)*(y i - y' i))| ≤ r)
    (hq : |volume μ (fun i => (x i*y i)*(z i - z' i))| ≤ r) :
    |volume μ (fun i => x i*y i*z i - x' i*y' i*z' i)| ≤ 11*r := by
  have he (i) : x i*y i*z i - x' i*y' i*z' i =
      (y' i*z' i)*(x i - x' i) + (x i*z' i)*(y i - y' i) + (x i*y i)*(z i - z' i) := by
    ring
  simp_rw [he,vol_add]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hd,abs_le.mp hp,abs_le.mp hq]

variable [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

theorem choose_three (h : Small θ) (hn : 1 ≤ θ^1000*n) (hf : UniformMap f) (hg : UniformMap g)
    (ha : Fintype.card A ≤ L) (hb : Fintype.card B ≤ L) (hl : L ≤ n*nextSize θ n)
    (hX : Fintype.card X ≤ K) (hY : Fintype.card Y ≤ K) (hk : K ≤ n*nextSize θ n)
    (hD : n*L ≤ Fintype.card (A × B)) (hP : n*K ≤ Fintype.card (X × B))
    (hQ : n*K ≤ Fintype.card (A × Y))
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ∃ T : Tables X Y A B, GoodTables f g T d p q (θ^80) := by
  have hi : BalancedRead (id : A × B → A × B) := uniform_id.read uniform_id
  obtain ⟨D,hu⟩ := fix_factor h hn ha hb hl hD hi hd hd' Prod.fst
    (fun _ _ => 1) (fun _ _ => ⟨zero_le_one,le_rfl⟩)
  simp only [one_mul] at hu
  have hj : BalancedRead (row g : X × Y → X × B) := uniform_id.read hg
  obtain ⟨P,hv⟩ := fix_factor h hn hX hY hk hP hj hp hp' (fun m => m.2.1)
    (fun m z => readPair (old f g) m.1 D z * readMean (col f) q m.2.2 z)
    (fun m => (factor_bounds _ _ _).prod (mean_bounds _ _ hq hq'))
  have hq0 : BalancedRead (col f : X × Y → A × Y) := hf.read uniform_id
  obtain ⟨Q,hw⟩ := fix_factor h hn hX hY hk hQ hq0 hq hq' (fun m => m.2.2)
    (fun m z => readPair (old f g) m.1 D z * readPair (row g) m.2.1 P z)
    (fun _ => (factor_bounds _ _ _).prod (factor_bounds _ _ _))
  refine ⟨⟨D,P,Q⟩,fun m μ ν hm hn' => ?_⟩
  have hu' := first_error f g hf hg hp hp' hq hq' m hm hn' (hu m)
  have h3 := triple_error (tensor μ ν) (readPair (old f g) m.1 D)
    (readPair (row g) m.2.1 P) (readPair (col f) m.2.2 Q)
    (readMean (old f g) d m.1) (readMean (row g) p m.2.1) (readMean (col f) q m.2.2)
    hu' (hv m μ ν hm hn') (hw m μ ν hm hn')
  exact h3.trans (by unfold accuracy; linarith only [pow_pos h.pos 80])
end V2

#print axioms V2.triple_error
#print axioms V2.choose_three
end
end RegularityTowerHeight
