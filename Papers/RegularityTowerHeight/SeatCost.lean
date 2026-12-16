import Papers.RegularityTowerHeight.Seats
import Papers.RegularityTowerHeight.WholeVertices
import Papers.RegularityTowerHeight.ColourCost
import Papers.RegularityTowerHeight.TransferRegular

/- v2 §5.1. Count ordered failures, including the diagonal. Charge the unassigned representatives. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {n m : ℕ} {J I : Type*} [Fintype J] [Fintype I] {H : Cells (Fin n)}
    {p : J → ℝ} {q : I → ℝ} {K : J → Fin n → ℝ} {D : I → Fin n → ℝ}

def weightBad (W : Fin n × Fin n → ℝ) (u v ε : ℝ) (p : J → ℝ) (q : I → ℝ)
    (K : J → Fin n → ℝ) (D : I → Fin n → ℝ) :=
  volume p (fun i => volume q (fun j => irregular W u v ε (K i) (D j)))

theorem seat_cost {W V : Fin n × Fin n → ℝ} {δ u v ε ζ τ : ℝ}
    (hp : Mixture p K) (hq : Mixture q D) (P : Seats H m p K τ) (Q : Seats H m q D τ)
    (hδ : 0 < δ) (hu : δ ≤ u) (hv : δ ≤ v) (he : δ ≤ ε)
    (hτ : τ ≤ δ^3/100) (hζ : (m:ℝ)^2 * ζ ≤ δ^3/100)
    (hw : Weak W V ζ) (hV : constantOn (blocks H H) V) (hV' : Bounded V) :
    ((faults W u v (2*ε) P.cells Q.cells).card : ℝ) ≤
      (m:ℝ) * m * weightBad W u v ε p q K D + m * (Fintype.card I : ℝ) +
        Fintype.card J * (m:ℝ) := by
  let L := fun i j => irregular W u v ε (K i) (D j)
  have hl (i j) : 0 ≤ L i j := by unfold L irregular;split <;> norm_num
  rw [sum_fee _ _ _ _ _ _ P.name Q.name]
  refine le_trans ?_ (total_marked hp.law hq.law m m L hl)
  refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
  cases s with
  | inr s => unfold fee;split <;> simp [marked]
  | inl s =>
    cases t with
    | inr t => unfold fee;split <;> simp [marked]
    | inl t =>
      change _ ≤ irregular W u v ε (K s.1) (D t.1)
      unfold irregular
      split
      · rename_i hr
        have h := transfer_regular (P.good s) (Q.good t) hw hV hV' hδ hu hv he hτ hζ hr
        have hgood := clean_of_regular (hδ.trans_le hu) (hδ.trans_le hv)
          (P.cells.nonempty_of_mem_parts (P.name (.inl s)).property)
          (Q.cells.nonempty_of_mem_parts (Q.name (.inl t)).property) h
        simp only [fee,not_true_eq_false,hgood,if_false,le_refl]
      · unfold fee;split <;> norm_num
end V2

#print axioms V2.seat_cost
end
end RegularityTowerHeight
