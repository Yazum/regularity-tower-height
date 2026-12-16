import Papers.RegularityTowerHeight.Pattern

/- v2 (3.4)–(3.6). One region, with its actual signal sum and independent sign flips. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y : Type*} [Fintype X] [Fintype Y] {s : ℕ}
    {μ : X → ℝ} {ν : Y → ℝ} {P : SitePrediction μ (Fin s)} {Q : SitePrediction ν (Fin s)}


variable {I : Type*} [Fintype I] [DecidableEq I] {θ u p q ε : ℝ}
  {E : I → Pattern X Y} {U : Fin s → Fin s → Prop} {W : X × Y → ℝ}
  {σ : I → Fin s → Y → ℝ} {R : I → SignFlips Q}

def regional (P : SitePrediction μ (Fin s)) (E : I → Pattern X Y)
    (σ : I → Fin s → Y → ℝ) (ε : ℝ) (x : X) (y : Y) :=
  clip ((20*ε)*∑ j, (E j).term P (σ j) x y)

def interference (P : SitePrediction μ (Fin s)) (E : I → Pattern X Y)
    (σ : I → Fin s → Y → ℝ) (ε : ℝ) (i : I) (z : X × Y) :=
  (20*ε)*∑ j ∈ univ.erase i, (E j).term P (σ j) z.1 z.2

structure Region (P : SitePrediction μ (Fin s)) (Q : SitePrediction ν (Fin s))
    (E : I → Pattern X Y) (U : Fin s → Fin s → Prop) (W : X × Y → ℝ)
    (σ : I → Fin s → Y → ℝ) (R : I → SignFlips Q) (θ u p q ε : ℝ) : Prop where
  tables : ∀ i, (E i).good u p q (θ^80)
  rows : ∀ i, SiteUniform P (E i).L
  cols : ∀ i, SiteUniform Q (E i).M
  pair : ∀ i j, i ≠ j → (E i).separate (E j) P Q
  signs : ∀ i z y, σ i z y = 1 ∨ σ i z y = -1
  body : ∀ i t y, Q.body ((R i).flip t y) ↔ Q.body y
  fixed : ∀ i t y j, (E j).M ((R i).flip t y) = (E j).M y
  same : ∀ i t z y, σ i z ((R i).flip t y) = siteSign t z * σ i z y
  other : ∀ i j, i ≠ j → ∀ t z y, σ j z ((R i).flip t y) = σ j z y
  value : ∀ x y, P.body x → Q.body y → U (P.site x) (Q.site y) →
    W (x,y) = regional P E σ ε x y
  count : (Fintype.card I:ℝ) * θ^5 ≤ 1
  variance : (20*ε)^2 * (Fintype.card I:ℝ) * (u^2*p*q) ≤ 1/10^6

namespace Region
variable (h : Region P Q E U W σ R θ u p q ε)
include h
omit [DecidableEq I] in
theorem other_term (i j : I) (hne : i ≠ j) (t x y) :
    (E j).term P (σ j) x ((R i).flip t y) = (E j).term P (σ j) x y := by
  simp only [Pattern.term,Pattern.signal,h.other i j hne,h.fixed]

omit [DecidableEq I] in
theorem own_term (i : I) (t x y) :
    (E i).term P (σ i) x ((R i).flip t y) =
      siteSign t (P.site x) * (E i).term P (σ i) x y := by
  simp only [Pattern.term,Pattern.signal,h.same,h.fixed,mul_assoc]

theorem unchanged (i : I) (t x y) :
    interference P E σ ε i (x,(R i).flip t y) = interference P E σ ε i (x,y) := by
  unfold interference
  exact congrArg ((20*ε)*·) (sum_congr rfl fun j hj =>
    h.other_term i j (mem_erase.mp hj).1.symm t x y)

end Region
end V2

#print axioms V2.Region.other_term
#print axioms V2.Region.own_term
#print axioms V2.Region.unchanged
end
end RegularityTowerHeight
