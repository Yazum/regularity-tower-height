import Papers.RegularityTowerHeight.NoEscape
import Papers.RegularityTowerHeight.Clipping
import Papers.RegularityTowerHeight.WordTable

/- §3.3, eq:reverse. Data for one active neighborhood. Only preservation of measure is used, even if the reversing map is an involution. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X Y J : Type*} [Fintype Y] {ν : Y → ℝ} {n : ℕ} {p ζ ε : ℝ}

structure ReverseBlock (ν : Y → ℝ) (W : X × Y → ℝ)
    (U : X → Prop) (N : Y → Prop) (L : X → J) (K : Y → Fin n)
    (T : WordTable J n p ζ) (ε : ℝ) where
  noise : X → Y → ℝ
  pulse : Y → ℝ
  rev : Y → Y
  area : 0 < event ν N
  uniform : ∀ k, (n:ℝ)*event ν (fun y => N y ∧ K y = k) = event ν N
  preserves : PreservesOn ν N rev
  active : ∀ y, N y → N (rev y)
  label : ∀ y, N y → K (rev y) = K y
  sign : ∀ y, N y → pulse (rev y) = pulse y
  reverse : ∀ x y, U x → N y → noise x (rev y) = -noise x y
  signal : ∀ y, N y → 8*ε < |pulse y| ∧ |pulse y| ≤ 1/4
  formula : ∀ x y, U x → N y → W (x,y) = clip (noise x y + pulse y*T.entry (L x) (K y))
  rare : ∀ k x, U x →
    event ν (fun y => (N y ∧ K y = k) ∧ 1/4 < |noise x y|) ≤
      (1/200)*event ν (fun y => N y ∧ K y = k)

namespace ReverseBlock
variable {W : X × Y → ℝ} {U : X → Prop} {N : Y → Prop} {L : X → J} {K : Y → Fin n}
    {T : WordTable J n p ζ} (B : ReverseBlock ν W U N L K T ε)

theorem exceptions (B : ReverseBlock ν W U N L K T ε) (hn : 0 < n)
    (F : Finset (Fin n)) (hf : 200*(F.card:ℝ) ≤ n) :
    event ν (fun y => N y ∧ K y ∈ F) ≤ 1/200*event ν N := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hn'
  rw [← event_labels,mul_sum]
  simp_rw [B.uniform,sum_const,nsmul_eq_mul]
  have hp := B.area
  linarith only [mul_le_mul_of_nonneg_right hf hp.le]

theorem on_bit {x : X} {y : Y} (hx : U x) (hy : N y) (hk : K y ∈ T.row (L x)) :
    W (x,y) = clip (B.noise x y + B.pulse y) ∧
    W (x,B.rev y) = clip (-B.noise x y + B.pulse y) := by
  rw [B.formula _ _ hx hy,B.formula _ _ hx (B.active _ hy),B.label _ hy,B.sign _ hy,
    B.reverse _ _ hx hy,WordTable.entry,if_pos hk,mul_one]
  exact ⟨rfl,rfl⟩

theorem off_bit {x : X} {y : Y} (hx : U x) (hy : N y) (hk : K y ∉ T.row (L x)) :
    W (x,y) + W (x,B.rev y) = 1 := by
  rw [B.formula _ _ hx hy,B.formula _ _ hx (B.active _ hy),B.label _ hy,B.sign _ hy,
    B.reverse _ _ hx hy,WordTable.entry,if_neg hk,mul_zero,add_zero,add_zero,reflected]
  ring

end ReverseBlock

#print axioms ReverseBlock.exceptions
#print axioms ReverseBlock.on_bit
#print axioms ReverseBlock.off_bit
end
end RegularityTowerHeight
