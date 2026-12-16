import Papers.RegularityTowerHeight.ModePrediction
import Papers.RegularityTowerHeight.Mark

/- v2 §3.1, (3.1). Initial site and list error on the three-lane finite type space. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open DataSpace
variable {s ℓ : ℕ} {R Z J : Type*} [Fintype R] [Fintype Z] [Nonempty R] [Nonempty Z]
    [NeZero s] [NeZero ℓ]

omit [Fintype R] [Fintype Z] [NeZero s] [NeZero ℓ] [Nonempty R] [Nonempty Z] in
theorem unique_marker (x : DataSpace s ℓ R Z) : ∑ k, flag (marker k x) ≤ 1 := by
  by_cases hx : body x <;> simp [marker,flag,hx]

theorem initial_cover [Fintype J] [Nonempty J]
    (P Q : SplitLaw (uniform (DataSpace s ℓ R Z)))
    {W : DataSpace s ℓ R Z × DataSpace s ℓ R Z → ℝ}
    {T : WordTable (Fin s × J) ℓ (1/2) (1/2)} {d : DataSpace s ℓ R Z → J}
    {a b ε : ℝ} (hw : Encodes W body marker (fun x => (site x,d x)) T)
    (ha : 0 < a) (he : ε < 1/2) (hs : 6*(ℓ:ℝ)*a ≤ 1)
    (hb : P.cost Q W a a ε ≤ b)
    (h0 : 8*(a+6*b) ≤ 1/100000)
    (ht : 10^4*a ≤ 1/1000) :
    ∃ g : P.Label → Fin s,
      (DataSpace.predict P g (1/10000)).siteError ≤ 1/100000 ∧
      (DataSpace.predict P g (1/10000)).error d (10^4*a) < (2/3)*(1/100) := by
  obtain ⟨f,_,hf⟩ := mode_prediction P Q hw marker_mass unique_marker
    ha he (NeZero.pos ℓ) hs hb
  let g := fun i => (f i).1
  let A := DataSpace.predict P g (1/10000)
  have hn := hf.trans h0
  refine ⟨g,le_trans ?_ hn,?_⟩
  · exact P.prior.mono fun i => (P.conditional i).event_mono fun _ h =>
      ⟨h.1,fun h' => h.2 (congrArg Prod.fst h')⟩
  have hh := A.start_error d (τ := 10^4*a) (by change (0:ℝ) ≤ 1/10000;norm_num)
    (by positivity) (fun i => (f i).2)
  refine lt_of_le_of_lt (hh.trans (add_le_add (add_le_add hn le_rfl) le_rfl)) ?_
  change (1:ℝ)/100000 + 1/10000 + 10^4*a < (2/3)*(1/100)
  linarith
end V2

#print axioms V2.unique_marker
#print axioms V2.initial_cover
end
end RegularityTowerHeight
