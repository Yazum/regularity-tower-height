import Papers.RegularityTowerHeight.TrimGroups
import Papers.RegularityTowerHeight.ResetSelection

/- v2 §4.2. At a large scale count only the losses on the chosen groups. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] {T H : Type*} [Fintype T] [Fintype H] {s : ℕ}
    {μ : X → ℝ} (P : SitePrediction μ (Fin s)) (L : X → H) (M : X → T) {τ q : ℝ}

def losses (τ : ℝ) :=
  restrict P (fun i x => P.covered L τ i x ∧ M x ∉ P.shortlist M τ i)
    (fun _ _ h => h.1.1)

def loss (τ : ℝ) (i h) := groupMass ((losses P L M τ).atom i) L h

theorem loss_bounds (i h) : 0 ≤ loss P L M τ i h ∧ loss P L M τ i h ≤ P.load L i h :=
  ⟨group_pos _ _ _ _,restrict_load P L _ _ i h⟩

theorem loss_listed (i h) (hl : 0 < loss P L M τ i h) : τ ≤ P.load L i h := by
  by_contra h'
  have he : loss P L M τ i h = 0 := by
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : (losses P L M τ).atom i x = 0
    · rw [hx,zero_mul]
    have hc : P.covered L τ i x := (restrict_zero P _ _ i x hx).1
    have hn : L x ≠ h := fun e => h' (e ▸ (mem_filter.mp hc.2).2)
    simp [flag,hn]
  exact hl.ne' he

def bigFactor (τ q : ℝ) (i h) :=
  flag (q ≤ loss P L M τ i h ∧ loss P L M τ i h < 2*q)

def big (τ q : ℝ) :=
  trim (losses P L M τ) L (bigFactor P L M τ q) (fun _ _ => flag_bounds _)

theorem big_group (i h) :
    groupMass ((big P L M τ q).atom i) L h =
      if q ≤ loss P L M τ i h ∧ loss P L M τ i h < 2*q then loss P L M τ i h else 0 := by
  rw [big,trim_old]
  simp [bigFactor,flag,loss]

theorem big_support (i x) (hx : (big P L M τ q).atom i x ≠ 0) :
    P.valid i ∧ P.load M i (M x) < τ := by
  have hy := (trim_support _ _ _ _ i x hx).1
  have hh : P.covered L τ i x ∧ M x ∉ P.shortlist M τ i := restrict_zero P _ _ i x hy
  exact ⟨hh.1.1.1,lt_of_not_ge (fun h => hh.2 (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

theorem big_type (ht : 0 < τ) (q : ℝ) (i t) :
    groupMass ((big P L M τ q).atom i) M t ≤ τ := by
  by_cases hh : P.load M i t < τ
  · exact (trim_le _ _ _ _ M i t).trans ((restrict_load P M _ _ i t).trans hh.le)
  have hz : groupMass ((big P L M τ q).atom i) M t = 0 := by
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : (big P L M τ q).atom i x = 0
    · rw [hx,zero_mul]
    have hn : M x ≠ t := fun e => hh (e ▸ (big_support P L M i x hx).2)
    simp [flag,hn]
  exact hz.le.trans ht.le
end V2

#print axioms V2.loss_bounds
#print axioms V2.loss_listed
#print axioms V2.big_group
#print axioms V2.big_support
#print axioms V2.big_type
end
end RegularityTowerHeight
