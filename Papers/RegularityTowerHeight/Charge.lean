import Papers.RegularityTowerHeight.RealSeats

/- v2 §5.1. Ordered failures after exact replication. Every spare is charged in both directions. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype I] [Fintype J] {μ : Measure X} {ν : Measure Y}
    {p : I → ℝ} {q : J → ℝ} {W : X × Y → ℝ} {m k : ℕ} {r : Params} {b : ℝ}

theorem charge (hp : Law p) (hq : Law q)
    (E : EqualLabels μ (Colour m p) m) (F : EqualLabels ν (Colour m q) m)
    (e : Fin m ≃ Colour m p) (f : Fin m ≃ Colour m q)
    (R : I → J → Prop) (h : ∀ (s : Pure m p) (t : Pure m q), R s.1 t.1 →
      OK μ ν W r {x | E.key x = .inl s} {y | F.key y = .inl t})
    (hc : RegularityTowerHeight.volume p (fun i =>
      RegularityTowerHeight.volume q (fun j => if R i j then 0 else 1)) ≤ b)
    (hm : 0 < m) (hi : Fintype.card I ≤ k) (hj : Fintype.card J ≤ k)
    (hk : 10 * (k:ℝ) ≤ b * m) :
    weight μ ν W r (E.cells e) (F.cells f) ≤ 2*b := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let L := fun i j => if R i j then (0:ℝ) else 1
  let H := fun (s : Colour m p) (t : Colour m q) =>
    if OK μ ν W r {x | E.key x = s} {y | F.key y = t} then (0:ℝ) else 1
  have he : weight μ ν W r (E.cells e) (F.cells f) =
      (∑ s, ∑ t, H s t) / ((m:ℝ)*m) := by
    unfold weight
    rw [← Equiv.sum_comp e (fun s => ∑ t, H s t),sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp f (H (e i)),sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [E.cells_mass,F.cells_mass]
    unfold H EqualLabels.cells
    dsimp only
    split <;> simp
  rw [he,div_le_iff₀ (by positivity)]
  have hl (i j) : 0 ≤ L i j := by unfold L;split <;> norm_num
  refine le_trans ?_ ((total_marked hp hq m m L hl).trans ?_)
  · refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
    cases s with
    | inr s => unfold H;split <;> simp [marked]
    | inl s =>
      cases t with
      | inr t => unfold H;split <;> simp [marked]
      | inl t =>
        change _ ≤ L s.1 t.1
        unfold L
        split
        next hr => rw [show H (.inl s) (.inl t) = 0 from if_pos (h s t hr)]
        next => unfold H;split <;> norm_num
  · refine (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (m:ℝ)*m))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hm'.le))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hm'.le)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hk hm'.le,show 0 ≤ (k:ℝ)*m by positivity]
end Measured
end V2

#print axioms V2.Measured.charge
end
end RegularityTowerHeight
