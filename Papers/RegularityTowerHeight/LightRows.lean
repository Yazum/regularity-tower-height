import Papers.RegularityTowerHeight.ListError
import Papers.RegularityTowerHeight.WordSuccess

/- §3.2. Identify the two row tests in each regularity class with the hit mass and its complement. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace SitePrediction
variable {X Z J : Type*} [Fintype X] [Fintype J] {μ : X → ℝ} (P : SitePrediction μ Z)
    (L : X → J) {τ : ℝ} (i : P.part.Label)

def lightMass (τ : ℝ) (j : J) :=
  event (P.part.post i) (fun x => P.unlisted L τ i x ∧ L x = j)

theorem light_total (τ : ℝ) : (∑ j, P.lightMass L i τ j) =
    event (P.part.post i) (P.unlisted L τ i) :=
  event_by_label _ _ _

theorem light_bounds (ht : 0 ≤ τ) (j : J) :
    0 ≤ P.lightMass L i τ j ∧ P.lightMass L i τ j ≤ τ := by
  refine ⟨((P.part.conditional i).event_bounds _).1,?_⟩
  by_cases h : τ ≤ P.load L i j
  · have hj := (show j ∈ P.shortlist L τ i from mem_filter.mpr ⟨mem_univ _,h⟩)
    have hx (x : X) : ¬(P.unlisted L τ i x ∧ L x = j) :=
      fun hh => hh.1.2 (hh.2.symm ▸ hj)
    simpa [lightMass,event,volume,flag,hx] using ht
  exact ((P.part.conditional i).event_mono (F := fun x => P.core i x ∧ L x = j)
    (fun _ hx => ⟨hx.1.1,hx.2⟩)).trans (le_of_not_ge h)

variable {n : ℕ} {p ζ : ℝ} (T : WordTable J n p ζ)

def rows (τ : ℝ) (k : Fin n) (b : Bool) (x : X) :=
  P.unlisted L τ i x ∧ (k ∈ T.row (L x) ↔ b = true)

theorem row_one (τ : ℝ) (k : Fin n) :
    event (P.part.post i) (P.rows L i T τ k true) = T.hit (P.lightMass L i τ) k := by
  let S := univ.filter fun j => k ∈ T.row j
  have he := event_labels (P.part.post i) (P.unlisted L τ i) L S
  simp only [S,mem_filter,mem_univ,true_and] at he
  unfold rows
  simp only [iff_true]
  rw [← he,WordTable.hit]
  simp only [lightMass,WordTable.entry,mul_ite,mul_one,mul_zero,sum_filter]

theorem row_zero (τ : ℝ) (k : Fin n) :
    event (P.part.post i) (P.rows L i T τ k false) =
      (∑ j, P.lightMass L i τ j) - T.hit (P.lightMass L i τ) k := by
  rw [P.light_total,← P.row_one,eq_sub_iff_add_eq,add_comm]
  unfold rows
  simp only [iff_true,Bool.false_eq_true,iff_false]
  exact event_cases _ _ _

theorem test_rows (ht : 0 ≤ τ) (hp : 0 < p) (hp' : p ≤ 1/2) (hz : 0 ≤ ζ)
    {a d : ℝ} (hd : 0 < d) (hs : 2*a ≤ p*d) (h : 800*(p*τ+ζ*p^2) ≤ (p*d)^2)
    (hl : d ≤ event (P.part.post i) (P.unlisted L τ i)) :
    ∃ B : Finset (Fin n), 200*(B.card:ℝ) ≤ n ∧
      ∀ k ∉ B, ∀ b, a ≤ event (P.part.post i) (P.rows L i T τ k b) := by
  rw [← P.light_total] at hl
  have he : (∑ j, P.lightMass L i τ j) ≤ 1 := (P.light_total L i τ).le.trans
    ((P.part.conditional i).event_bounds _).2
  refine ⟨_,T.few_misses (P.light_bounds L i ht) ht he hp hz hd hl h,fun k hk b => ?_⟩
  have ha := T.two_tests hp hp' hs hl hk
  cases b
  · rw [P.row_zero];exact ha.2
  · rw [P.row_one];exact ha.1

end SitePrediction

#print axioms SitePrediction.light_bounds
#print axioms SitePrediction.test_rows
end
end RegularityTowerHeight
