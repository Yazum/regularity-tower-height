import Papers.RegularityTowerHeight.BigScale
import Papers.RegularityTowerHeight.ScaleFamily

/- v2 (4.1). A groupwise inequality. Each large uncharged group pays its share of the residual. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] {T H : Type*} [Fintype T] [Fintype H] {s : ℕ}
    {μ : X → ℝ} (P : SitePrediction μ (Fin s)) (L : X → H) (M : X → T) {τ q : ℝ} (D : Scales τ)

def ordinary (j : Fin D.r) : Selection P :=
  if D.q j = τ then least P L D.pos else big P L M τ (D.q j)

theorem ordinary_groups (j : Fin D.r) :
    LowerGroups (ordinary P L M D j) (pairLabel L M) Prod.fst τ (τ/D.q j) ∧
    UpperGroups (ordinary P L M D j) (pairLabel L M) Prod.fst (D.q j) (τ/D.q j) := by
  unfold ordinary
  split
  next h =>
    rw [h,div_self D.pos.ne']
    exact least_groups P L M D.pos
  exact big_groups P L M D.pos (D.positive j)

theorem ordinary_reference (ht : τ ≤ 1/10^6) (hi : P.threshold = 1/10^4) (j : Fin D.r) :
    Reference (ordinary P L M D j) (pairLabel L M) Prod.fst (τ/D.q j) := by
  unfold ordinary
  split
  next h =>
    rw [h,div_self D.pos.ne']
    exact least_reference P L M D.pos hi
  next h => exact big_reference P L M D.pos ht ((D.range j).resolve_left h) hi

theorem group_charge (i h) :
    loss P L M τ i h ≤ charge *
      (∑ j, groupMass ((ordinary P L M D j).atom i) L h) + (charge^2*τ)*P.load L i h := by
  have ht := D.pos
  have hc : 1 ≤ charge := by unfold charge;norm_num
  have ht' := P.load_nonneg L i h
  have hrem : 0 ≤ charge^2*τ*P.load L i h := by positivity
  let G (j : Fin D.r) := groupMass ((ordinary P L M D j).atom i) L h
  have hG (j) : 0 ≤ G j := group_pos _ _ _ _
  have hsum (j) : G j ≤ ∑ k, G k := single_le_sum (fun k _ => hG k) (mem_univ j)
  by_cases hb : charge*τ ≤ loss P L M τ i h
  · obtain ⟨j,h₁,h₂,h₃⟩ := D.cover _ hb (group_le_one P (losses P L M τ) L i h)
    have he : G j = loss P L M τ i h := by
      unfold G ordinary
      rw [if_neg (D.ne j h₃),big_group,if_pos ⟨h₁,h₂⟩]
    exact he.ge.trans (((hsum j).trans (le_mul_of_one_le_left
      (sum_nonneg fun k _ => hG k) hc)).trans (le_add_of_nonneg_right hrem))
  have hbase : 0 ≤ charge * ∑ j, G j := mul_nonneg (zero_le_one.trans hc) (sum_nonneg fun j _ => hG j)
  by_cases he : P.load L i h ≤ 1/charge
  · by_cases hl : 0 < loss P L M τ i h
    · obtain ⟨j,hj⟩ := D.first
      have hm : G j = τ := by
        unfold G ordinary
        rw [if_pos hj,least_group,if_pos ⟨loss_listed P L M i h hl,he⟩]
      exact (le_of_not_ge hb).trans ((mul_le_mul_of_nonneg_left (hm.ge.trans (hsum j))
        (zero_le_one.trans hc)).trans (le_add_of_nonneg_right hrem))
    exact (le_of_not_gt hl).trans (add_nonneg hbase hrem)
  have hx : 1 ≤ P.load L i h * charge :=
    ((div_lt_iff₀ (lt_of_lt_of_le zero_lt_one hc)).mp (lt_of_not_ge he)).le
  refine (le_of_not_ge hb).trans (le_add_of_nonneg_of_le hbase ?_)
  calc
    charge*τ ≤ charge*τ*(P.load L i h * charge) := le_mul_of_one_le_right (by positivity) hx
    _ = _ := by ring
end V2

#print axioms V2.ordinary_groups
#print axioms V2.ordinary_reference
#print axioms V2.group_charge
end
end RegularityTowerHeight
