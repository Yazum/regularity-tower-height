import Papers.RegularityTowerHeight.RowColumnScore
import Papers.RegularityTowerHeight.ShoreParameters

/- v2 (2.2) and §2.2. A failed lagged pair forces more than buε²/16 of column energy. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m n : ℕ} (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : X × Y → ℝ} (P : Partition X m) (Q : Partition Y n) {ξ : ℝ}

theorem lag (h : Kernel W) {r : ℕ} (R : Partition Y r)
    (hrow : familyCut ν μ (fun z => W z.swap) Q P ξ)
    (hmono : total P Q (blockEnergy μ ν W) ≤ total P R (blockEnergy μ ν W)) :
    total P R (columnEnergy μ ν W) - total P R (blockEnergy μ ν W) ≤
      total P R (columnEnergy μ ν W) - total P Q (columnEnergy μ ν W) + 2*ξ := by
  have hr := reverse μ ν P Q h hrow
  linarith only [hr.1,hr.2,hmono]

def increment (p : Params) := p.b * p.ε^2 * p.u / 16

theorem error_budgets {p : Params} (hp : 0 < p.lo) (hs : p.hi ≤ 1/10) :
    p.lo^6 ≤ p.ε/2 * (p.u*p.v) * (p.b/2) ∧
    increment p + 2*p.lo^6 ≤ (p.ε/2)^2 * p.u * (p.b/2) := by
  obtain ⟨hu,hv,hb,he⟩ := params_bounds p
  have ha : p.lo^6 ≤ p.lo^4/100 := by
    have ht := pow_le_pow_left₀ hp.le (hu.1.trans (hu.2.trans hs)) 2
    linarith only [mul_le_mul_of_nonneg_left ht (pow_nonneg hp.le 4)]
  have hd := mul_le_mul he.1 hb.1 hp.le (hp.le.trans he.1)
  have hf := mul_le_mul hu.1 hv.1 hp.le (hp.le.trans hu.1)
  have hg := mul_le_mul hu.1 he.1 hp.le (hp.le.trans hu.1)
  have he' := mul_nonneg (hp.le.trans he.1) (hp.le.trans hb.1)
  have h₁ := mul_le_mul hd hf (mul_self_nonneg _) he'
  have h₂ := mul_le_mul hd hg (mul_self_nonneg _) he'
  unfold increment
  constructor <;> linarith only [ha,h₁,h₂,pow_nonneg hp.le 4]

theorem progress (h : Kernel W) {p : Params} (hp : 0 < p.lo) (hs : p.hi ≤ 1/10)
    {r : ℕ} (R : Partition Y r)
    (hrow : familyCut ν μ (fun z => W z.swap) Q P (p.lo^6))
    (hmono : total P Q (blockEnergy μ ν W) ≤ total P R (blockEnergy μ ν W))
    (hcol : familyCut μ ν W P R (p.lo^6)) (hf : p.b < weight μ ν W p P R) :
    total P Q (columnEnergy μ ν W) + increment p < total P R (columnEnergy μ ν W) := by
  obtain ⟨hu,hv,_,he⟩ := params_bounds p
  have hu' := hp.trans_le hu.1
  have hv' := hp.trans_le hv.1
  have he' := hp.trans_le he.1
  have hb := error_budgets hp hs
  have hc := le_of_mul_le_mul_left
    ((col_score μ ν P R p hu' hv' hcol).trans hb.1) (by positivity)
  have hr : p.b/2 < rowBad μ ν W p P R := by
    linarith only [hf,hc,bad_split μ ν W p P R]
  have hg := (row_score μ ν P R p h he').trans (lag μ ν P Q h R hrow hmono)
  have ht := mul_lt_mul_of_pos_left hr (by positivity : 0 < (p.ε/2)^2 * p.u)
  linarith only [hb.2,ht,hg]
end Measured
end V2

#print axioms V2.Measured.lag
#print axioms V2.Measured.error_budgets
#print axioms V2.Measured.progress
end
end RegularityTowerHeight
