import Papers.RegularityTowerHeight.FiniteEvents

/- §3.1, eq:list. Load is measured in the full class, with the valid site slice kept explicit. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X Z J : Type*} [Fintype X] [Fintype J] {μ : X → ℝ}

structure SitePrediction {X : Type*} [Fintype X] (μ : X → ℝ) (Z : Type*) where
  part : SplitLaw μ
  body : X → Prop
  site : X → Z
  guess : part.Label → Z
  threshold : ℝ

namespace SitePrediction
variable (P : SitePrediction μ Z)

def slice (i : P.part.Label) (x : X) := P.body x ∧ P.site x = P.guess i
def valid (i : P.part.Label) := P.threshold ≤ event (P.part.post i) (P.slice i)
def core (i : P.part.Label) (x : X) := P.valid i ∧ P.slice i x

def load (L : X → J) (i : P.part.Label) (j : J) :=
  event (P.part.post i) (fun x => P.core i x ∧ L x = j)

def shortlist (L : X → J) (τ : ℝ) (i : P.part.Label) :=
  univ.filter fun j => τ ≤ P.load L i j

def covered (L : X → J) (τ : ℝ) (i : P.part.Label) (x : X) :=
  P.core i x ∧ L x ∈ P.shortlist L τ i

def missed (L : X → J) (τ : ℝ) (i : P.part.Label) (x : X) :=
  P.body x ∧ ¬P.covered L τ i x

def error (L : X → J) (τ : ℝ) :=
  volume P.part.weight fun i => event (P.part.post i) (P.missed L τ i)

def siteError :=
  volume P.part.weight fun i =>
    event (P.part.post i) (fun x => P.body x ∧ P.site x ≠ P.guess i)

omit [Fintype J] in
theorem load_nonneg (L : X → J) (i : P.part.Label) (j : J) :
    0 ≤ P.load L i j := ((P.part.conditional i).event_bounds _).1

theorem load_total (L : X → J) (i : P.part.Label) :
    (∑ j, P.load L i j) = event (P.part.post i) (P.core i) :=
  event_by_label _ _ _

theorem listed (L : X → J) (τ : ℝ) (i : P.part.Label) :
    ∑ j ∈ P.shortlist L τ i, P.load L i j = event (P.part.post i) (P.covered L τ i) :=
  event_labels _ _ _ _

theorem list_size (L : X → J) (τ : ℝ) (i : P.part.Label) :
    τ * ((P.shortlist L τ i).card:ℝ) ≤ 1 := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum fun _ h => (mem_filter.mp h).2).trans ((P.listed L τ i).le.trans
    ((P.part.conditional i).event_bounds _).2)

theorem missed_eq (L : X → J) (τ : ℝ) (i : P.part.Label) :
    event (P.part.post i) (P.covered L τ i) + event (P.part.post i) (P.missed L τ i) =
      event (P.part.post i) P.body := by
  have h : (fun x => P.body x ∧ P.covered L τ i x) = P.covered L τ i :=
    funext fun _ => propext ⟨fun h => h.2,fun h => ⟨h.1.2.1,h⟩⟩
  have he := event_cases (P.part.post i) P.body (P.covered L τ i)
  rw [h] at he
  exact he

theorem error_eq (L : X → J) (τ : ℝ) :
    volume P.part.weight (fun i => event (P.part.post i) (P.covered L τ i)) +
      P.error L τ = event μ P.body := by
  unfold error
  rw [← vol_add,← P.part.event_avg P.body]
  exact congrArg _ (funext fun i => P.missed_eq L τ i)

end SitePrediction

#print axioms SitePrediction.listed
#print axioms SitePrediction.list_size
#print axioms SitePrediction.error_eq
end
end RegularityTowerHeight
