import Papers.RegularityTowerHeight.HiddenLevels
import Papers.RegularityTowerHeight.ColourCost

/- The deterministic U5 conversion. The first theorem uses literally the
same integer colouring on both sides. The second allows independent shores. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    {W : X × X → ℝ} {ζ δ ε : ℝ}

theorem fault_arith {i j : ℕ} {E F : ℝ} (hE : E ≤ δ) (hi : (i:ℝ) ≤ δ*m)
    (hj : (j:ℝ) ≤ δ*m) (hf : F ≤ (m:ℝ)*m*E + m*(i:ℝ) + j*(m:ℝ)) :
    F ≤ (m:ℝ)^2 * (3*δ) := by
  have h0 := Nat.cast_nonneg (α := ℝ) m
  linarith only [hf,mul_le_mul_of_nonneg_left hE (mul_self_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_left hi h0,mul_le_mul_of_nonneg_left hj h0]

theorem U5 {k : ℕ} (h : Mixed W δ k) (hw : Bounded W) (hδ : 0 < δ) (h1 : 4*δ ≤ 1)
    (hm : 0 < m) (hn : m ≤ Fintype.card X) (hk : (k:ℝ) ≤ δ*m)
    (H : Cells X) (hweak : Weak W (step H H W) ζ)
    (hτ : slippage H m ≤ (δ/2)^3/100) (hζ : (m:ℝ)^2 * ζ ≤ (δ/2)^3/100) :
    ∃ P : Cells X, P.IsEquipartition ∧ P.parts.card = m ∧
      ((faults W (4*δ) (4*δ) (4*(δ/2)) P P).card:ℝ) ≤ (m:ℝ)^2 * (3*δ) := by
  obtain ⟨J,inst,q,K,hJ,hq,hc⟩ := h
  obtain ⟨P⟩ := colouring_exists hq H hm hn
  have hk' := (Nat.cast_le.mpr hJ).trans hk
  have hhalf : δ/2 ≤ δ := by linarith
  exact ⟨P.cells,P.equi,P.count,fault_arith hc hk' hk'
    (colour_cost hq hq P P hm (by positivity) hhalf hhalf le_rfl h1 h1 hτ hζ hweak
      (project_const _ _) (project_bounds _ _ hw))⟩

theorem rectangular_U5 {J I : Type*} [Fintype J] [Fintype I]
    {p : J → ℝ} {q : I → ℝ} {K : J → X → ℝ} {D : I → X → ℝ}
    {u v b : ℝ} (hp : Mixture p K) (hq : Mixture q D) (hc : expense W u v ε p q K D ≤ b)
    (hw : Bounded W) (hδ : 0 < δ) (hu : δ ≤ u) (hv : δ ≤ v) (he : δ ≤ ε)
    (hu' : 4*u ≤ 1) (hv' : 4*v ≤ 1)
    (hm : 0 < m) (hn : m ≤ Fintype.card X)
    (hJ : (Fintype.card J:ℝ) ≤ b*m) (hI : (Fintype.card I:ℝ) ≤ b*m)
    (H : Cells X) (hweak : Weak W (step H H W) ζ)
    (hτ : slippage H m ≤ δ^3/100) (hζ : (m:ℝ)^2 * ζ ≤ δ^3/100) :
    ∃ P Q : Cells X, P.IsEquipartition ∧ Q.IsEquipartition ∧
      P.parts.card = m ∧ Q.parts.card = m ∧
      ((faults W (4*u) (4*v) (4*ε) P Q).card:ℝ) ≤ (m:ℝ)^2 * (3*b) := by
  obtain ⟨P⟩ := colouring_exists hp H hm hn
  obtain ⟨Q⟩ := colouring_exists hq H hm hn
  exact ⟨P.cells,Q.cells,P.equi,Q.equi,P.count,Q.count,fault_arith hc hI hJ
    (colour_cost hp hq P Q hm hδ hu hv he hu' hv' hτ hζ hweak
      (project_const _ _) (project_bounds _ _ hw))⟩

#print axioms U5
#print axioms rectangular_U5
end
end RegularityTowerHeight
