import Papers.RegularityTowerHeight.DataFlips
import Papers.RegularityTowerHeight.Region

/- v2 §3.2. Install the site-indexed sign coordinates on the finite data space. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open DataSpace
variable {s ℓ : ℕ} {J Z I : Type*} [Fintype J] [Fintype Z] [DecidableEq J]
    [Fintype I]
    {θ u p q ε : ℝ}
    (P Q : SplitLaw (uniform (SignSpace s ℓ J Z))) (g : P.Label → Fin s)
    (k : Q.Label → Fin s) (ι : ℝ)
    (E : I → Pattern (SignSpace s ℓ J Z) (SignSpace s ℓ J Z))
    (a : I → J) (U : Fin s → Fin s → Prop)
    (W : SignSpace s ℓ J Z × SignSpace s ℓ J Z → ℝ)

def regionValue (x y : SignSpace s ℓ J Z) (E : I → Pattern (SignSpace s ℓ J Z)
    (SignSpace s ℓ J Z)) (a : I → J) (ε : ℝ) :=
  clip (20*ε * ∑ i, readSign (a i) (site x) y * (E i).signal x y)

theorem actual_region (ha : Function.Injective a)
    (ht : ∀ i, (E i).good u p q (θ^80))
    (hr : ∀ i, SiteUniform (predict P g ι) (E i).L)
    (hc : ∀ i, SiteUniform (predict Q k ι) (E i).M)
    (hp : ∀ i j, i ≠ j → (E i).separate (E j) (predict P g ι) (predict Q k ι))
    (hf : ∀ i t y j, (E j).M (flipSign (a i) t y) = (E j).M y)
    (hw : ∀ x y, body x → body y → U (site x) (site y) → W (x,y) = regionValue x y E a ε)
    (hn : (Fintype.card I:ℝ) * θ^5 ≤ 1)
    (hv : (20*ε)^2 * (Fintype.card I:ℝ) * (u^2*p*q) ≤ 1/10^6) :
    Region (predict P g ι) (predict Q k ι) E U W (fun i => readSign (a i))
      (fun i => dataFlips (a i) Q k ι) θ u p q ε :=
  ⟨ht,hr,hc,hp,fun i => read_range (a i),fun _ _ _ => Iff.rfl,hf,
    fun i => read_own (a i),fun _ _ h => read_other (ha.ne h),hw,hn,hv⟩
end V2

#print axioms V2.actual_region
end
end RegularityTowerHeight
