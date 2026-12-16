import Papers.RegularityTowerHeight.WeakSteps
import Papers.RegularityTowerHeight.SeatCost

/- v2 §5.1. Exact parameters, including the non-strict cutoff and the uniform integer budget. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {n m k : ℕ} {W : Fin n × Fin n → ℝ} {δ u v ε b : ℝ}

def quotaCount (k : ℕ) (δ : ℝ) : ℕ := ⌈10*k/δ⌉₊
def cutSize (m : ℕ) (δ : ℝ) := δ^3 / (100*(m:ℝ)^2)
def largeOrder (m n : ℕ) (δ : ℝ) :=
  100 * ((weakCount (cutSize m δ):ℝ)+1)*m / δ^3 ≤ n

theorem quota_bounds (hk : 0 < k) (hδ : 0 < δ) (hb : δ ≤ b) :
    0 < quotaCount k δ ∧ 10*(k:ℝ) ≤ δ*quotaCount k δ ∧ ⌈b⁻¹⌉₊ ≤ quotaCount k δ := by
  have h : 10*(k:ℝ) ≤ δ*quotaCount k δ := by
    rw [mul_comm δ];exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  refine ⟨Nat.ceil_pos.mpr (by positivity),h,Nat.ceil_le.mpr ?_⟩
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [← one_div,div_le_iff₀ (hδ.trans_le hb),mul_comm]
  exact (by linarith only [h1,h] : (1:ℝ) ≤ δ*quotaCount k δ).trans
    (mul_le_mul_of_nonneg_right hb (by positivity))

theorem order_bounds (hδ : 0 < δ) (h1 : δ ≤ 1) (hn : largeOrder m n δ) :
    m ≤ n ∧ ((weakCount (cutSize m δ):ℝ)+1)*m ≤ δ^3/100*n := by
  unfold largeOrder at hn
  rw [div_le_iff₀ (by positivity : 0 < δ^3)] at hn
  have h := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) (pow_le_one₀ hδ.le h1 (n := 3))
  have ht : 0 ≤ (weakCount (cutSize m δ):ℝ)*m := by positivity
  exact ⟨Nat.cast_le (α := ℝ) |>.mp (by linarith only [h,hn,ht,Nat.cast_nonneg (α := ℝ) n]),
    by linarith only [hn]⟩

structure Rounding (W : Fin n × Fin n → ℝ) (m : ℕ) (δ : ℝ) where
  H : Cells (Fin n)
  bound : ((H.parts.card:ℝ)+1)*m ≤ δ^3/100*n
  weak : Weak W (step H H W) (cutSize m δ)
  cap : Bounded (step H H W)
  size : m ≤ n
  pos : 0 < m

theorem rounding (hw : Bounded W) (hm : 0 < m) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (hn : largeOrder m n δ) : Nonempty (Rounding W m δ) := by
  obtain ⟨hle,hb⟩ := order_bounds hδ h1 hn
  letI : NeZero n := ⟨(hm.trans_le hle).ne'⟩
  obtain ⟨H,hH,hV,h⟩ := weak_steps hw (by unfold cutSize;positivity : 0 < cutSize m δ)
  exact ⟨⟨H,(mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hH) le_rfl)
    (by positivity)).trans hb,h,hV,hle,hm⟩⟩

variable {J I : Type*} [Fintype J] [Fintype I]
    {p : J → ℝ} {q : I → ℝ} {K : J → Fin n → ℝ} {D : I → Fin n → ℝ}

theorem Rounding.make (R : Rounding W m δ) (hδ : 0 < δ) (hp : Mixture p K) :
    Nonempty (Seats R.H m p K (δ^3/100)) :=
  seats hp R.pos R.size (by positivity) R.bound

theorem Rounding.count (R : Rounding W m δ) (hδ : 0 < δ) (hu : δ ≤ u)
    (hv : δ ≤ v) (he : δ ≤ ε) (hb : δ ≤ b) (hk : 10*(k:ℝ) ≤ δ*m)
    (hp : Mixture p K) (hq : Mixture q D) (hj : Fintype.card J ≤ k) (hi : Fintype.card I ≤ k)
    (hc : weightBad W u v ε p q K D ≤ b)
    (P : Seats R.H m p K (δ^3/100)) (Q : Seats R.H m q D (δ^3/100)) :
    ((faults W u v (2*ε) P.cells Q.cells).card:ℝ) ≤ (2*b)*m*m := by
  have hm := R.pos
  have hζ : (m:ℝ)^2 * cutSize m δ ≤ δ^3/100 := by
    unfold cutSize
    field_simp
    exact le_rfl
  have h := seat_cost hp hq P Q hδ hu hv he le_rfl hζ R.weak (project_const _ _) R.cap
  have hf : (Fintype.card J:ℝ) + Fintype.card I ≤ b * m := by
    have h' := hk.trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
    linarith only [h',Nat.cast_le (α := ℝ) |>.mpr hj,Nat.cast_le (α := ℝ) |>.mpr hi,
      Nat.cast_nonneg (α := ℝ) k]
  linarith only [h,mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left hc (mul_self_nonneg (m:ℝ))]
end V2

#print axioms V2.quota_bounds
#print axioms V2.order_bounds
#print axioms V2.rounding
#print axioms V2.Rounding.count
end
end RegularityTowerHeight
