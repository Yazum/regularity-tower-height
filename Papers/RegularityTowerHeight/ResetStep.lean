import Papers.RegularityTowerHeight.DetectsLevel
import Papers.RegularityTowerHeight.ResetGroups
import Papers.RegularityTowerHeight.RegionSum

/- v2 (3.14). One reset restores a one-percent uncovered body fraction. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X Y : Type*} [Fintype X] [Fintype Y] {θ : ℝ}
    {μ : X → ℝ} {ν : Y → ℝ} {P : SitePrediction μ (Fin (siteCount θ))} {Q : SitePrediction ν (Fin (siteCount θ))}



variable {T V : Type} [Fintype T] [Fintype V] [Nonempty T] [Nonempty V]
    {a b α cost : ℝ} (L : X → T) (M : Y → V) (D : Tables T V Unit V)

theorem reset_step (ht : Small θ) (ha : θ ≤ a) (hb : θ ≤ b)
    (ha' : 10^4*a ≤ 1/10^6) (hα : 10^6*b ≤ α)
    (hi : P.threshold = 1/10000) (hp : P.siteError ≤ 1/100000) (hm : event ν Q.body = 2/3)
    (h : DetectsLevel (θ := θ) P Q (resetPattern L M D) a 1 (10^4*a/(1/1000)) 1 α cost)
    (hc : cost ≤ 9/4*b)
    (hold : Q.error M (10^4*a) ≤ 2/3*(1/10)) :
    P.error L (10^4*a) < 2/3*(1/100) := by
  by_contra! hnew
  have ha₀ := ht.pos.trans_le ha
  have hb₀ := ht.pos.trans_le hb
  let A := resetRow P L (10^4*a) (1/1000)
  let B := resetCol Q M (10^4*a)
  have h₁ : (8:ℝ)/1000 ≤ A.total := by
    have hk := reset_row_total P L (τ := 10^4*a) (c := 1/1000)
      (by rw [hi];norm_num) (by norm_num)
    unfold A
    linarith only [hnew,hp,hi,hk]
  have h₂ : (9:ℝ)/10 ≤ B.total := by
    unfold B
    rw [reset_col_total Q M hm]
    linarith only [hold]
  have ht₀ : 0 < 10^4*a := by positivity
  obtain ⟨hx,hx'⟩ := row_groups P L ht₀ (c := 1/1000) (by norm_num) (by norm_num)
  obtain ⟨hy,hy'⟩ := col_groups Q M (τ := 10^4*a)
  have href := row_reference P L ht₀ (c := 1/1000) (by norm_num)
    (by rw [hi];norm_num) (by rw [hi];linarith only [ha'])
  have hcost := (h A B hx hy hx' hy' href).trans hc
  have hprod := mul_le_mul (mul_le_mul hα h₁ (by norm_num) (by linarith only [hα,hb₀]))
    h₂ (by norm_num) (mul_nonneg (by linarith only [hα,hb₀]) (by linarith only [h₁]))
  have hs : θ^20 ≤ b := by
    exact le_trans (by simpa using pow_le_pow_of_le_one ht.pos.le ht.one (by decide : 1 ≤ 20)) hb
  linarith only [hcost,hprod,hs,hb₀]
end V2

#print axioms V2.reset_step
end
end RegularityTowerHeight
