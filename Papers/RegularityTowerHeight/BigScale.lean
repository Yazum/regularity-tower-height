import Papers.RegularityTowerHeight.LossGroups
import Papers.RegularityTowerHeight.LeastScale

/- v2 §4.2. New unlisted labels bound the mass of each selected pair type. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] {T H : Type*} [Fintype T] [Fintype H] {s : ℕ}
    {μ : X → ℝ} (P : SitePrediction μ (Fin s)) (L : X → H) (M : X → T) {τ q : ℝ}

theorem big_groups (ht : 0 < τ) (hq : 0 < q) :
    LowerGroups (big P L M τ q) (pairLabel L M) Prod.fst τ (τ/q) ∧
    UpperGroups (big P L M τ q) (pairLabel L M) Prod.fst q (τ/q) := by
  refine ⟨fun i h => ?_,fun i h => ?_,fun i t => ?_⟩
  · change groupMass _ L h = 0 ∨ τ/(τ/q) ≤ groupMass _ L h
    rw [big_group,show τ/(τ/q) = q by field_simp]
    split
    next he => exact Or.inr he.1
    exact Or.inl rfl
  · change groupMass _ L h ≤ 2*q
    rw [big_group]
    split
    next he => exact he.2.le
    positivity
  rw [mul_div_cancel₀ _ hq.ne']
  exact (group_proj _ ((big P L M τ q).atom_pos i) (pairLabel L M) Prod.snd t).trans
    (big_type P L M ht q i t.2)

theorem big_reference (ht : 0 < τ) (ht' : τ ≤ 1/10^6) (hq : charge*τ ≤ q)
    (hi : P.threshold = 1/10^4) :
    Reference (big P L M τ q) (pairLabel L M) Prod.fst (τ/q) := by
  intro i x hx
  obtain ⟨hv,hl⟩ := big_support P L M i x hx
  have hpos : 1/10^4 ≤ event (P.part.post i) (P.slice i) := hi ▸ hv
  have hlaw := given_law (P.part.conditional i) (by linarith : 0 < event (P.part.post i) (P.slice i))
  have hp : 0 < q := by unfold charge at hq;linarith
  have hh := group_proj _ hlaw.pos (pairLabel L M) Prod.snd (pairLabel L M x)
  change _ ≤ groupMass _ M (M x) at hh
  rw [slice_group P M hv] at hh
  have hu : P.load M i (M x) / event (P.part.post i) (P.slice i) ≤ 1/100 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  refine (add_le_add (hh.trans hu) ((mul_le_of_le_one_right (div_nonneg ht.le hp.le)
    (hlaw.event_bounds _).2).trans (show τ/q ≤ 1/charge from
    (div_le_div_iff₀ hp (by unfold charge;norm_num)).mpr (by linarith)))).trans ?_
  unfold charge
  norm_num
end V2

#print axioms V2.big_groups
#print axioms V2.big_reference
end
end RegularityTowerHeight
