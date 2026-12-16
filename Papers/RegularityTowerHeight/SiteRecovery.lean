import Papers.RegularityTowerHeight.Prediction
import Papers.RegularityTowerHeight.ListError

/- §3.1. Decode the initial site and first label together, allowing arbitrary dependence on all coordinates. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X Y Z J : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
  {μ : X → ℝ} {ν : Y → ℝ} (P : SplitLaw μ) (Q : SplitLaw ν)
  {n : ℕ} {W : X × Y → ℝ} {a ε b : ℝ}

def Encodes (W : X × Y → ℝ) (body : X → Prop) (g : Fin n → Y → Prop)
    (d : X → J) (T : WordTable J n (1/2) (1/2)) :=
  ∀ k x y, body x → g k y → W (x,y) = T.entry (d x) k

theorem predicts [Nonempty J] (hn : 0 < n)
    {body : X → Prop} {g : Fin n → Y → Prop} {d : X → J} {T : WordTable J n (1/2) (1/2)}
    (hm : ∀ k, event ν (g k) = 1/(3*n)) (hw : Encodes W body g d T)
    (hW : Bounded W) (ha : 0 ≤ a) (he : 0 ≤ ε) (hb : P.cost Q W a a ε ≤ b) :
    ∃ e : P.Label → J, volume P.weight (fun i =>
      event (P.post i) (fun x => body x ∧ d x ≠ e i)) ≤ 48*n*(b+max a ε) := by
  obtain ⟨e,h⟩ := initial_prediction Q T d hn P
    (r := fun x => flag (body x)) (g := fun k y => flag (g k y))
    (fun _ => flag_bounds _) (fun _ _ => flag_bounds _) hm
    (fun k x y hx hy => hw k x y (by by_contra h; simp [flag,h] at hx)
      (by by_contra h; simp [flag,h] at hy)) hW ha he hb
  refine ⟨e,le_trans ?_ h⟩
  refine P.prior.mono fun i => (P.conditional i).mono fun x => ?_
  change flag (body x ∧ d x ≠ e i) ≤ wrong _ _ _ _
  rw [flag_and]
  by_cases ht : d x = e i <;> simp [wrong,flag,ht]

theorem predicts_pair [Nonempty Z] [Nonempty J] (hn : 0 < n)
    {body : X → Prop} {g : Fin n → Y → Prop} {z : X → Z} {L : X → J}
    {T : WordTable (Z × J) n (1/2) (1/2)}
    (hm : ∀ k, event ν (g k) = 1/(3*n))
    (hw : Encodes W body g (fun x => (z x,L x)) T)
    (hW : Bounded W) (ha : 0 ≤ a) (he : 0 ≤ ε) (hb : P.cost Q W a a ε ≤ b)
    {ι τ : ℝ} (hi : 0 ≤ ι) (ht : 0 ≤ τ) :
    ∃ guess : P.Label → Z,
      let S : SitePrediction μ Z := ⟨P,body,z,guess,ι⟩
      S.siteError ≤ 48*n*(b+max a ε) ∧ S.error L τ ≤ 48*n*(b+max a ε) + ι + τ := by
  obtain ⟨e,h⟩ := predicts P Q hn hm hw hW ha he hb
  let S : SitePrediction μ Z := ⟨P,body,z,fun i => (e i).1,ι⟩
  refine ⟨fun i => (e i).1,le_trans ?_ h,(S.start_error L hi ht (fun i => (e i).2)).trans
    (add_le_add (add_le_add h le_rfl) le_rfl)⟩
  exact P.prior.mono fun i => (P.conditional i).event_mono fun _ hx =>
    ⟨hx.1,fun heq => hx.2 (congrArg Prod.fst heq)⟩

#print axioms predicts
#print axioms predicts_pair
end
end RegularityTowerHeight
