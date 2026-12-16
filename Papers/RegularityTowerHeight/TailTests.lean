import Papers.RegularityTowerHeight.TestAverage

/- v2 (3.12). Each of the four exceptional tails has mass at most a. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y : Type*} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
  {a ε : ℝ} {W : X × Y → ℝ}


theorem outside_tails (hn : Law ν) (ha : 0 < a) (F : Y → ℝ) (c : ℝ)
    (h : ∀ E : Y → Prop, a ≤ event ν E → |volume (givenEvent ν E) F - c| ≤ ε) :
    event ν (fun y => ε < |F y - c|) ≤ 2*a := by
  have up : event ν (fun y => ε < F y - c) ≤ a := by
    by_contra! h'
    let E := fun y => ε < F y - c
    have he : a < event ν E := h'
    have hh := given_law hn (ha.trans he)
    have hh' : ε < volume (givenEvent ν E) (fun y => F y - c) :=
      hh.strict (fun y hy => given_support (μ := ν) (E := E) (x := y) hy)
    rw [vol_sub,hh.const] at hh'
    exact (abs_le.mp (h E he.le)).2.not_gt hh'
  have lo : event ν (fun y => ε < c - F y) ≤ a := by
    by_contra! h'
    let E := fun y => ε < c - F y
    have he : a < event ν E := h'
    have hh := given_law hn (ha.trans he)
    have hh' : ε < volume (givenEvent ν E) (fun y => c - F y) :=
      hh.strict (fun y hy => given_support (μ := ν) (E := E) (x := y) hy)
    rw [vol_sub,hh.const] at hh'
    linarith only [hh',abs_le.mp (h E he.le)]
  rw [two_mul]
  refine (hn.event_union ?_).trans (add_le_add up lo)
  intro y hy
  rcases lt_abs.mp hy with h'|h'
  · exact Or.inl h'
  · exact Or.inr (by linarith)

theorem detecting_columns (hr : Room W a a ε μ ν) (hn : Law ν) (ha : 0 < a)
    (he : 0 ≤ ε) {u v : X → ℝ} (hu : Submass μ a u) (hv : Submass μ a v) :
    event ν (fun y => 4*ε < |testAverage W u y - testAverage W v y|) ≤ 4*a := by
  obtain ⟨c,hc⟩ := test_center hr hn ha
  have h1 := outside_tails hn ha _ _ (hc u hu)
  have h2 := outside_tails hn ha _ _ (hc v hv)
  rw [show 4*a = 2*a+2*a by ring]
  refine (hn.event_union ?_).trans (add_le_add h1 h2)
  intro y hy
  by_contra! hf
  rcases lt_abs.mp hy with h'|h' <;> linarith only [h',he,abs_le.mp hf.1,abs_le.mp hf.2]
end V2

#print axioms V2.outside_tails
#print axioms V2.detecting_columns
end
end RegularityTowerHeight
