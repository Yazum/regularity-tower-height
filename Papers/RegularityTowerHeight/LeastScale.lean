import Papers.RegularityTowerHeight.TrimGroups
import Papers.RegularityTowerHeight.ResetGroups

/- v2 §4.2. At the least scale charge an entire small listed group, including retained labels. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] {T H : Type*} [Fintype H] {s : ℕ}
    {μ : X → ℝ} (P : SitePrediction μ (Fin s)) (L : X → H) (M : X → T) {τ q : ℝ}

def pairLabel (x : X) := (L x,M x)

def charge : ℝ := 10^6

def smallFactor (τ : ℝ) (i : P.part.Label) (h : H) :=
  if τ ≤ P.load L i h ∧ P.load L i h ≤ 1/charge then τ / P.load L i h else 0

omit [Fintype H] in
theorem small_bounded (ht : 0 < τ) (i) : Bounded (smallFactor P L τ i) := by
  intro h
  unfold smallFactor
  split
  next he =>
    have hp := ht.trans_le he.1
    exact ⟨div_nonneg ht.le hp.le,(div_le_one hp).mpr he.1⟩
  exact ⟨le_rfl,zero_le_one⟩

def least (ht : 0 < τ) :=
  trim (resetCol P L τ) L (smallFactor P L τ) (small_bounded P L ht)

theorem least_group (ht : 0 < τ) (i h) :
    groupMass ((least P L ht).atom i) L h =
      if τ ≤ P.load L i h ∧ P.load L i h ≤ 1/charge then τ else 0 := by
  rw [least,trim_old,reset_col_group,smallFactor]
  split_ifs with h₁ h₂ h₃
  · exact mul_div_cancel₀ _ (ht.trans_le h₂.1).ne'
  · rw [mul_zero]
  · exact (h₁ (mem_filter.mpr ⟨mem_univ _,h₃.1⟩)).elim
  rw [zero_mul]

theorem least_groups (ht : 0 < τ) :
    LowerGroups (least P L ht) (pairLabel L M) Prod.fst τ 1 ∧
    UpperGroups (least P L ht) (pairLabel L M) Prod.fst τ 1 := by
  have hg (i h) : groupMass ((least P L ht).atom i) L h ≤ τ := by
    rw [least_group]
    split <;> linarith
  refine ⟨fun i h => ?_,fun i h => (hg i h).trans (by linarith),fun i t => ?_⟩
  · change groupMass _ L h = 0 ∨ τ/1 ≤ groupMass _ L h
    rw [least_group,div_one]
    split <;> simp
  rw [mul_one]
  exact (group_proj _ ((least P L ht).atom_pos i) (pairLabel L M) Prod.fst t).trans (hg i t.1)

theorem least_reference (ht : 0 < τ) (hi : P.threshold = 1/10^4) :
    Reference (least P L ht) (pairLabel L M) Prod.fst 1 := by
  intro i x hx
  have hv := ((least P L ht).atom_support hx).1
  have hn := (trim_support _ _ _ _ i x hx).2
  have hh : P.load L i (L x) ≤ 1/charge := by
    by_contra h
    exact hn (if_neg (fun e => h e.2))
  have hpos : 1/10^4 ≤ event (P.part.post i) (P.slice i) := hi ▸ hv
  have hbound : groupMass (givenEvent (P.part.post i) (P.slice i)) L (L x) ≤ 1/100 := by
    rw [slice_group P L hv]
    exact (div_le_iff₀ (by linarith)).mpr (by unfold charge at hh;linarith)
  have hlaw := given_law (P.part.conditional i) (by linarith : 0 < event (P.part.post i) (P.slice i))
  rw [one_mul]
  exact (add_le_add ((group_proj _ hlaw.pos (pairLabel L M) Prod.fst _).trans hbound)
    hbound).trans (by norm_num)
end V2

#print axioms V2.least_group
#print axioms V2.least_groups
#print axioms V2.least_reference
end
end RegularityTowerHeight
