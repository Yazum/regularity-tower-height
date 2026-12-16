import Papers.RegularityTowerHeight.BlockLaw
import Papers.RegularityTowerHeight.TypeTests
import Papers.RegularityTowerHeight.ShoreObstruction
import Papers.RegularityTowerHeight.ShoreJoint

/- §5.2. Convert uniform fractional regularity into a bound on the averaged conditional losses. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace Shores
variable {n : ℕ} {s t : Finset (Fin n)} {D : Table n} {p : Params}

theorem block_center (hs : s.Nonempty) (ht : t.Nonempty)
    (hb : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) :
    0 ≤ RegularityTowerHeight.density D s t (fun _ => 1) (fun _ => 1) ∧
      RegularityTowerHeight.density D s t (fun _ => 1) (fun _ => 1) ≤ 1 := by
  have ha : 0 < (#s:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hd : 0 < (#t:ℝ) := by exact_mod_cast card_pos.mpr ht
  simp only [RegularityTowerHeight.density,rect,one_mul,sum_const,nsmul_eq_mul,mul_one]
  refine ⟨div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (hb _ _).1)
    (by positivity),(div_le_one (by positivity)).mpr ?_⟩
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    (sum_le_sum (s := s) (fun i _ => sum_le_sum (s := t) (fun j _ => (hb i j).2)))

theorem block_room (hs : s.Nonempty) (ht : t.Nonempty)
    (hb : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (hu : 0 < p.u) (hv : 0 < p.v)
    (h : unitGood D p s t) :
    Room (fun z => D z.1 z.2) p.u p.v p.ε (blockLaw s) (blockLaw t) := by
  refine ⟨_,block_center hs ht hb,?_⟩
  intro x y hx hy
  obtain ⟨f,hf,ha,he,hr⟩ := block_test hs hx
  obtain ⟨g,hg,hb',hd,hl⟩ := block_test ht hy
  have hf' := h f g (fun i _ => hf i) (fun j _ => hg j) ha hb'
  have ha' : 0 < (#s:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hd' : 0 < (#t:ℝ) := by exact_mod_cast card_pos.mpr ht
  have hj : rect s t D f g = (#s:ℝ) * #t *
      RegularityTowerHeight.volume (tensor x y) (fun z => D z.1 z.2) := by
    unfold rect
    rw [hr,vol_product]
    simp_rw [hl (D _)]
    rw [mul_assoc]
    exact congrArg _ (vol_smul _ _ _)
  rw [RegularityTowerHeight.density,hj,he,hd] at hf'
  exact center_eval (mul_pos ha' hd') (mul_pos (hu.trans_le hx.2) (hv.trans_le hy.2)) hf'

theorem partition_cost {P Q : Cells (Fin n)} (hn : 0 < n)
    (hb : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (hu : 0 < p.u) (hv : 0 < p.v)
    (h : unitRegular D p P Q) :
    (partitionLaw P hn).cost (partitionLaw Q hn) (fun z => D z.1 z.2) p.u p.v p.ε ≤ p.b := by
  obtain ⟨B,hB,hc,hr⟩ := h
  let F := fun s t : Finset (Fin n) => mass s * (mass t *
    loss (fun z => D z.1 z.2) p.u p.v p.ε (blockLaw s) (blockLaw t))
  have he : (∑ z ∈ P.parts ×ˢ Q.parts, F z.1 z.2) =
      (partitionLaw P hn).cost (partitionLaw Q hn) (fun z => D z.1 z.2) p.u p.v p.ε := by
    change _ = ∑ i : P.parts, mass i.val * ∑ j : Q.parts, mass j.val *
      loss (fun z => D z.1 z.2) p.u p.v p.ε (blockLaw i.val) (blockLaw j.val)
    simp_rw [mul_sum]
    rw [sum_product,← sum_attach P.parts]
    exact sum_congr rfl fun a _ => (sum_attach Q.parts (F a.val)).symm
  rw [← he,← sum_subset hB (f := fun z => F z.1 z.2) (by
    intro z hz hz'
    obtain ⟨hs,ht⟩ := mem_product.mp hz
    have ht' := block_room (P.nonempty_of_mem_parts hs) (Q.nonempty_of_mem_parts ht)
      hb hu hv (hr _ hs _ ht hz')
    simp only [F,loss,if_pos ht',mul_zero])]
  refine (sum_le_sum fun z _ => ?_).trans hc
  unfold F loss
  split
  · rw [mul_zero,mul_zero]
    exact mul_nonneg (mass_nonneg _) (mass_nonneg _)
  · rw [mul_one]

end Shores

#print axioms Shores.block_center
#print axioms Shores.block_room
#print axioms Shores.partition_cost
end
end RegularityTowerHeight
