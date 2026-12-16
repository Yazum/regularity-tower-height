import Papers.RegularityTowerHeight.ListSelection

/- v2 (3.14). Retain the covered old columns and the sufficiently heavy unlisted new rows. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] {T H : Type*} [Fintype T] {s : ℕ}
    {μ : X → ℝ} (P : SitePrediction μ (Fin s)) (L : X → T) {τ c : ℝ}

def resetCol (τ : ℝ) := restrict P (P.covered L τ) (fun _ _ h => h.1)

def eligible (τ c : ℝ) (i : P.part.Label) (x : X) :=
  P.unlisted L τ i x ∧ c ≤ event (P.part.post i) (P.unlisted L τ i)

def resetRow (τ c : ℝ) := restrict P (eligible P L τ c) (fun _ _ h => h.1.1)

theorem reset_col_total (h : event μ P.body = 2/3) :
    (resetCol P L τ).total = 1 - 3/2 * P.error L τ := by
  rw [resetCol,restrict_total]
  linarith only [P.error_eq L τ,h]

theorem eligible_mass (i : P.part.Label) :
    (resetRow P L τ c).mass i =
      if c ≤ event (P.part.post i) (P.unlisted L τ i) then
        event (P.part.post i) (P.unlisted L τ i) else 0 := by
  rw [resetRow,restrict_mass]
  unfold eligible
  split
  next h => simp only [h,and_true]
  next h =>
    simp only [h,and_false]
    simp [event,volume,flag]

theorem reset_row_total (hi : 0 ≤ P.threshold) (hc : 0 ≤ c) :
    3/2*(P.error L τ - P.siteError - P.threshold - c) ≤ (resetRow P L τ c).total := by
  have h (i) : event (P.part.post i) (P.unlisted L τ i) ≤ (resetRow P L τ c).mass i + c := by
    rw [eligible_mass]
    split <;> linarith
  have hm := P.part.prior.mono h
  rw [vol_add,P.part.prior.const] at hm
  rw [Selection.sum_mass]
  have he : volume (Selection.weight P) (resetRow P L τ c).mass =
      3/2*volume P.part.weight (resetRow P L τ c).mass := by
    simp only [volume,Selection.weight,mul_sum,mul_assoc]
  rw [he]
  linarith only [P.split_error L (τ := τ) hi,hm]

theorem reset_row_support (i x) (hx : (resetRow P L τ c).atom i x ≠ 0) :
    P.valid i ∧ P.load L i (L x) < τ := by
  have hu : eligible P L τ c i x := restrict_zero P _ _ i x hx
  exact ⟨hu.1.1.1,lt_of_not_ge (fun h => hu.1.2 (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

theorem reset_col_group (i) (t : T) :
    groupMass ((resetCol P L τ).atom i) L t =
      if t ∈ P.shortlist L τ i then P.load L i t else 0 := by
  rw [resetCol,restrict_group]
  have he : (fun x => P.covered L τ i x ∧ L x = t) =
      (fun x => (P.core i x ∧ L x = t) ∧ t ∈ P.shortlist L τ i) := by
    funext x
    by_cases h : L x = t <;> simp [SitePrediction.covered,h]
  rw [he]
  split
  next h => simp only [h,and_true,SitePrediction.load]
  next h => simp [h,event,volume,flag]
end V2

#print axioms V2.reset_col_total
#print axioms V2.eligible_mass
#print axioms V2.reset_row_total
#print axioms V2.reset_row_support
#print axioms V2.reset_col_group
end
end RegularityTowerHeight
