import Papers.RegularityTowerHeight.Tables

/- v2 (3.10)–(3.11). Exact two-signal mean, including all collisions. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {T V H K : Type*} (f : T → H) (g : V → K)
  (d p q : ℝ) (x x' : T) (y y' : V)

def allSix : Masks := ((true,true),(true,true),(true,true))

theorem product_signals (D : Tables T V H K) :
    D.product f g allSix ((x,x'),(y,y')) = D.signal f g x y * D.signal f g x' y' := by
  simp only [Tables.product,Tables.signal,allSix,readPair,sampled,endpoint,pick,if_true,
    Bool.false_eq_true,if_false,old,row,col]
  ring

theorem product_mean :
    target f g d p q allSix ((x,x'),(y,y')) =
      (d*p*q) * (if f x' = f x ∧ g y' = g y then
        (if x' = x then 1 else p) * (if y' = y then 1 else q) else d*p*q) := by
  simp only [target,allSix,readMean,pairMean,endpoint,pick,if_true,
    Bool.false_eq_true,if_false,old,row,col,Prod.mk.injEq]
  by_cases h : f x' = f x ∧ g y' = g y
  · rw [if_pos h]
    simp only [h.1,h.2,true_and,and_true,if_true]
    rw [@eq_comm _ x x',@eq_comm _ y y']
    split_ifs <;> ring
  have hu : ¬ (f x = f x' ∧ g y = g y') := fun k => h ⟨k.1.symm,k.2.symm⟩
  have hv : ¬ (x = x' ∧ g y = g y') := fun k => hu ⟨congrArg f k.1,k.2⟩
  have hw : ¬ (f x = f x' ∧ y = y') := fun k => hu ⟨k.1,congrArg g k.2⟩
  rw [if_neg h,if_neg hu,if_neg hv,if_neg hw]
  ring

theorem reference_mean (hw : 0 ≤ d*p*q) (hp : 0 ≤ p) :
    target f g d p q allSix ((x,x'),(y,y)) ≤
      d*p*q * (d*p*q + (flag (x' = x) + p * flag (f x' = f x))) := by
  rw [product_mean]
  apply mul_le_mul_of_nonneg_left _ hw
  simp only [and_true,mul_one,if_true]
  by_cases h : f x' = f x
  · rw [if_pos h]
    unfold flag
    rw [if_pos h]
    split_ifs <;> linarith
  rw [if_neg h]
  exact le_add_of_nonneg_right (add_nonneg (flag_bounds _).1 (mul_nonneg hp (flag_bounds _).1))
end V2

#print axioms V2.product_signals
#print axioms V2.product_mean
#print axioms V2.reference_mean
end
end RegularityTowerHeight
