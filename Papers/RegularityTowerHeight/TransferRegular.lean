import Papers.RegularityTowerHeight.RegularPair
import Papers.RegularityTowerHeight.Representative

/- v2 §5.1. Keep both test sizes unchanged while doubling the tolerance. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] [DecidableEq X] {H : Cells X}
    {V W : X × X → ℝ} {A B μ ν x y : X → ℝ} {δ u v ε τ ζ m : ℝ}

theorem transfer_regular (hA : Replacement H m τ A μ) (hB : Replacement H m τ B ν)
    (hw : Weak W V ζ) (hc : constantOn (blocks H H) V) (hV : Bounded V)
    (hδ : 0 < δ) (hu : δ ≤ u) (hv : δ ≤ v) (he : δ ≤ ε)
    (hτ : τ ≤ δ^3/100) (hζ : m^2 * ζ ≤ δ^3/100)
    (h : regularPair W u v ε μ ν) : regularPair W u v (2*ε) A B := by
  intro x y hx hy
  obtain ⟨a,b,ha,hb,ea,eb,ht⟩ := compare_test hA hB hw hc hV hx hy
  have hm := compare_mean hA hB hw hc hV
  have hp := h a b ha hb
  rw [ea,eb] at hp
  let T := (∑ i, x i)*(∑ i, y i)
  have hx' := (sum_le_sum fun i _ => (hx.1 i).2).trans_eq hA.current.total
  have hy' := (sum_le_sum fun i _ => (hy.1 i).2).trans_eq hB.current.total
  have h0 := hδ.le.trans (hu.trans hx.2)
  have h1 := hδ.le.trans (hv.trans hy.2)
  have h2 : T ≤ 1 := (mul_le_of_le_one_right h0 hy').trans hx'
  have h3 : 0 ≤ T := mul_nonneg h0 h1
  have h4 : δ^3 ≤ ε*T := by
    rw [pow_succ',sq]
    exact mul_le_mul he (mul_le_mul (hu.trans hx.2) (hv.trans hy.2) hδ.le h0)
      (mul_self_nonneg _) (hδ.le.trans he)
  have hc' : |volume (tensor μ ν) W * T - volume (tensor A B) W * T| ≤ 2*τ + 5*m^2 * ζ := by
    rw [← sub_mul,abs_mul,abs_of_nonneg h3,abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans hm
  have h5 := abs_sub_le (volume (tensor x y) W) (volume (tensor a b) W) (volume (tensor A B) W * T)
  have h6 := abs_sub_le (volume (tensor a b) W) (volume (tensor μ ν) W * T) (volume (tensor A B) W * T)
  change |volume (tensor x y) W - volume (tensor A B) W*T| ≤ 2*ε*T
  change |volume (tensor a b) W - volume (tensor μ ν) W*T| ≤ ε*T at hp
  linarith only [h4,h5,h6,hc',hp,ht,hτ,hζ,pow_nonneg hδ.le 3]
end V2

#print axioms V2.transfer_regular
end
end RegularityTowerHeight
