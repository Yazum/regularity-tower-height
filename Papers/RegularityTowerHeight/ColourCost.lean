import Papers.RegularityTowerHeight.Clean

/- U5. Count all bad ordered pairs, charging spares and the inherited
failures. The same construction can be used twice or on only one side. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X J I : Type*} [Fintype X] [DecidableEq X] [Fintype J] [Fintype I]
  {H : Cells X} {m : ℕ} {p : J → ℝ} {q : I → ℝ} {K : J → X → ℝ} {D : I → X → ℝ}

structure Colouring (H : Cells X) (m : ℕ) (p : J → ℝ) (K : J → X → ℝ) where
  cells : Cells X
  equi : cells.IsEquipartition
  count : cells.parts.card = m
  name : Colour m p ≃ cells.parts
  good : ∀ s : Pure m p, Matches H (K s.1) (actual m (name (.inl s)).val) (slippage H m)

theorem colouring_exists (hp : Mixture p K) (H : Cells X) (hm : 0 < m)
    (hn : m ≤ Fintype.card X) : Nonempty (Colouring H m p K) := by
  obtain ⟨P,he,hsize,e,hq⟩ := actual_matches hp H hm hn
  exact ⟨⟨P,he,hsize,e,hq⟩⟩

def faults (W : X × X → ℝ) (u v ε : ℝ) (P Q : Cells X) :=
  (P.parts ×ˢ Q.parts).filter fun z => ¬Clean W u v ε z.1 z.2

def fee (W : X × X → ℝ) (u v ε : ℝ) (A B : Finset X) : ℝ :=
  if ¬Clean W u v ε A B then 1 else 0

theorem sum_fee (W : X × X → ℝ) (u v ε : ℝ) (P Q : Cells X) (e : J ≃ P.parts)
    (f : I ≃ Q.parts) :
    ((faults W u v ε P Q).card : ℝ) =
      ∑ i, ∑ j, fee W u v ε (e i).val (f j).val := by
  calc
    _ = ∑ z ∈ P.parts ×ˢ Q.parts, fee W u v ε z.1 z.2 := by
      unfold fee faults
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    _ = ∑ a : P.parts, ∑ b : Q.parts, fee W u v ε a.val b.val := by
      rw [sum_product,← sum_attach P.parts]
      exact sum_congr rfl fun a _ => (sum_attach Q.parts _).symm
    _ = _ := by
      rw [← Equiv.sum_comp e (fun a => ∑ b : Q.parts, fee W u v ε a.val b.val)]
      exact sum_congr rfl fun i _ => (Equiv.sum_comp f (fun b =>
        fee W u v ε (e i).val b.val)).symm

theorem unit_le_slippage (H : Cells X) (m : ℕ) : unitMass X m ≤ slippage H m :=
  le_mul_of_one_le_left (unitMass_nonneg X m) (by simp)

theorem colour_cost {W V : X × X → ℝ} {δ u v ε ζ : ℝ}
    (hp : Mixture p K) (hq : Mixture q D) (P : Colouring H m p K) (Q : Colouring H m q D)
    (hm : 0 < m) (hδ : 0 < δ) (hu : δ ≤ u) (hv : δ ≤ v) (he : δ ≤ ε)
    (hu' : 4*u ≤ 1) (hv' : 4*v ≤ 1)
    (hτ : slippage H m ≤ δ^3/100) (hζ : (m:ℝ)^2 * ζ ≤ δ^3/100)
    (hw : Weak W V ζ) (hV : constantOn (blocks H H) V) (hV' : Bounded V) :
    ((faults W (4*u) (4*v) (4*ε) P.cells Q.cells).card : ℝ) ≤
      (m:ℝ) * m * expense W u v ε p q K D + m * (Fintype.card I : ℝ) +
        Fintype.card J * (m:ℝ) := by
  let L := fun i j => loss W u v ε (K i) (D j)
  have hl (i j) : 0 ≤ L i j := by unfold L loss;split <;> norm_num
  rw [sum_fee _ _ _ _ _ _ P.name Q.name]
  refine le_trans ?_ (total_marked hp.law hq.law m m L hl)
  refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
  have h1 : δ ≤ 1 := by linarith only [hu,hu']
  have hsl := ((unit_le_slippage H m).trans hτ).trans (cost_small hδ h1)
  have hA := actual_near P.equi P.count hm (P.name s)
  have hB := actual_near Q.equi Q.count hm (Q.name t)
  cases s with
  | inr s => unfold fee;split <;> simp [marked]
  | inl s =>
    cases t with
    | inr t => unfold fee;split <;> simp [marked]
    | inl t =>
      change _ ≤ loss W u v ε (K s.1) (D t.1)
      unfold loss
      split
      · rename_i hr
        have room := transfer_room hδ h1 hu hv he hτ hζ hw hV hV' (P.good s) (Q.good t)
          (by linarith only [hA.2,hsl,h1]) (by linarith only [hB.2,hsl,h1])
          (fun i => (actual_sub m _ i).2) (fun i => (actual_sub m _ i).2)
          (hp.pure_bound s) (hq.pure_bound t) hr
        have hgood := clean_of_room (by linarith only [hA.1,hsl,hu,hu'] :
            1/2 ≤ ∑ i, actual m (P.name (.inl s)).val i)
          (by linarith only [hB.1,hsl,hu,hu'] : 1/2 ≤ ∑ i, actual m (Q.name (.inl t)).val i)
          (hδ.trans_le hu) (hδ.trans_le hv) hu' hv' room
        simp only [fee,not_true_eq_false,hgood,if_false,le_refl]
      · unfold fee;split <;> norm_num

#print axioms colouring_exists
#print axioms sum_fee
#print axioms colour_cost
end
end RegularityTowerHeight
