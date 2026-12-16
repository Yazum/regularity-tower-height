import Papers.RegularityTowerHeight.Actual
import Papers.RegularityTowerHeight.StepBridge

/- U5 and §78. Transfer a certified room to the integer colouring.
The two subset thresholds need not coincide. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
theorem cost_small {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) : δ^3 / 100 ≤ δ := by
  have ht := pow_le_pow_of_le_one hδ.le h1 (by decide : 1 ≤ 3)
  rw [pow_one] at ht
  linarith

theorem room_arith {a b x y δ ε t k z w : ℝ}
    (hδ : 0 < δ) (he : δ ≤ ε) (hx : δ ≤ x) (hy : δ ≤ y)
    (hx' : x ≤ 2) (hy' : y ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hax : a ≤ x) (hby : b ≤ y) (ht : t ≤ δ^3/100) (hk : k ≤ δ^3/100)
    (hd : x ≤ a+t) (hd' : y ≤ b+t) (hw : w ≤ ε * (a*b))
    (hz : z ≤ w + 2*k + x*y - a*b) : z ≤ 2*ε*(x*y) := by
  have hε := hδ.le.trans he
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul hax hby hb (hδ.le.trans hx)) hε
  have h₂ : δ^3 ≤ ε*(x*y) := by
    rw [pow_succ' δ 2,sq]
    exact mul_le_mul he (mul_le_mul hx hy hδ.le (hδ.le.trans hx))
      (mul_self_nonneg _) hε
  have h₃ := mul_le_mul (sub_le_iff_le_add'.mpr hd |>.trans ht) hy'
    (hδ.le.trans hy) (by positivity : 0 ≤ δ^3/100)
  have h₄ := mul_le_mul (sub_le_iff_le_add'.mpr hd' |>.trans ht) (hax.trans hx')
    ha (by positivity : 0 ≤ δ^3/100)
  linarith only [hz,hw,h₁,h₂,h₃,h₄,hk,pow_nonneg hδ.le 3]

variable {X : Type*} [Fintype X] [DecidableEq X] {H : Cells X} {W V : X × X → ℝ}
  {u v ε δ ζ τ m : ℝ} {μ ν A B : X → ℝ}

theorem transfer_room (hδ : 0 < δ) (h1 : δ ≤ 1) (hu : δ ≤ u) (hv : δ ≤ v)
    (he : δ ≤ ε) (hτ : τ ≤ δ^3/100) (hζ : m^2 * ζ ≤ δ^3/100)
    (hw : Weak W V ζ) (hV : constantOn (blocks H H) V) (hV' : Bounded V)
    (hm : Matches H μ A τ) (hn : Matches H ν B τ)
    (ha : (∑ t, A t) ≤ 2) (hb : (∑ t, B t) ≤ 2)
    (hA : ∀ t, A t ≤ m * uniform X t) (hB : ∀ t, B t ≤ m * uniform X t)
    (hμ : ∀ t, μ t ≤ m * uniform X t) (hν : ∀ t, ν t ≤ m * uniform X t)
    (hr : Room W u v ε μ ν) : Room W (2*u) (2*v) (2*ε) A B := by
  obtain ⟨c,hc,ht⟩ := hr
  refine ⟨c,hc,?_⟩
  intro x y hx hy
  obtain ⟨a,ha',hax,hd⟩ := hm x hx.1
  obtain ⟨b,hb',hby,hd'⟩ := hn y hy.1
  have hsmall := hτ.trans (cost_small hδ h1)
  have h := ht a b ⟨ha',by linarith only [hu,hx.2,hd,hsmall]⟩
    ⟨hb',by linarith only [hv,hy.2,hd',hsmall]⟩
  have hgap := bridge (x := x) (y := y) (a := a) (b := b) (m := m) hw hV hV' hc
    (fun t => ⟨(hx.1 t).1,(hx.1 t).2.trans (hA t)⟩)
    (fun t => ⟨(hy.1 t).1,(hy.1 t).2.trans (hB t)⟩)
    (fun t => ⟨(ha' t).1,(ha' t).2.trans (hμ t)⟩)
    (fun t => ⟨(hb' t).1,(hb' t).2.trans (hν t)⟩) hax hby
  rw [mul_assoc 2 (m^2)] at hgap
  exact room_arith hδ he (by linarith only [hu,hx.2,hδ]) (by linarith only [hv,hy.2,hδ])
    ((sum_le_sum fun t _ => (hx.1 t).2).trans ha)
    ((sum_le_sum fun t _ => (hy.1 t).2).trans hb)
    (sum_nonneg fun t _ => (ha' t).1) (sum_nonneg fun t _ => (hb' t).1)
    hax.sum_le hby.sum_le hτ hζ hd hd' h hgap

#print axioms room_arith
#print axioms transfer_room
end
end RegularityTowerHeight
