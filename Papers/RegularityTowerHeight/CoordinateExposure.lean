import Papers.RegularityTowerHeight.RestrictEvent
import Papers.RegularityTowerHeight.Sampling

/- v2 §3.2. Resample a product coordinate, retaining the mean and all the other change bounds. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open Function
variable {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] {w : I → Ω → ℝ}

theorem prod_law (hw : ∀ i, Law (w i)) : Law (productLaw w) :=
  ⟨fun _ => prod_nonneg (fun i _ => (hw i).pos _), productLaw_sum _ fun i => (hw i).total⟩

def averageAt (w : I → Ω → ℝ) (i : I) (f : (I → Ω) → ℝ) (x : I → Ω) :=
  volume (w i) fun y => f (update x i y)

omit [Fintype Ω] in
theorem exchange (w : I → Ω → ℝ) (i : I) (x : I → Ω) (b : Ω) :
    productLaw w (update x i b) * w i (x i) = productLaw w x * w i b := by
  unfold productLaw
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ (fun j => w j (x j)) (mem_univ i),
    update_self]
  have he : ∏ j ∈ univ.erase i, w j (update x i b j) =
      ∏ j ∈ univ.erase i, w j (x j) := prod_congr rfl fun j hj => by
    rw [update_of_ne (mem_erase.mp hj).1]
  rw [he,mul_right_comm]

theorem average_total (hw : ∀ i, Law (w i)) (i : I) (f : (I → Ω) → ℝ) :
    volume (productLaw w) (averageAt w i f) = volume (productLaw w) f := by
  let r : (I → Ω) × Ω → (I → Ω) × Ω := fun z => (update z.1 i z.2,z.1 i)
  have hr : Involutive r := by rintro ⟨x,b⟩;simp [r,update_idem]
  have h := Equiv.sum_comp hr.toPerm
    (fun z => tensor (productLaw w) (w i) z * f z.1)
  have he : volume (tensor (productLaw w) (w i)) (fun z => f (update z.1 i z.2)) =
      volume (tensor (productLaw w) (w i)) (fun z => f z.1) := by
    refine Eq.trans ?_ h
    refine sum_congr rfl fun z _ => ?_
    change _ = (productLaw w (update z.1 i z.2) * w i (z.1 i)) * f (update z.1 i z.2)
    rw [exchange]
    rfl
  rw [vol_product,vol_product] at he
  simp only [(hw i).const] at he
  exact he

def Reads (S : Finset I) (f : (I → Ω) → ℝ) :=
  ∀ x y, (∀ j ∈ S, x j = y j) → f x = f y

def Influence (c : I → ℝ) (f : (I → Ω) → ℝ) :=
  ∀ i x y, (∀ j, j ≠ i → x j = y j) → f x - f y ≤ c i

omit [Fintype I] in
theorem Reads.erase {i : I} {S : Finset I} {f : (I → Ω) → ℝ} (h : Reads (insert i S) f) :
    Reads S (averageAt w i f) := by
  refine fun x y hxy => congrArg (volume (w i)) (funext fun b => h _ _ ?_)
  intro j hj
  by_cases hji : j = i
  · subst j;simp
  simp only [update_of_ne hji]
  exact hxy j ((mem_insert.mp hj).resolve_left hji)

omit [Fintype I] in
theorem Influence.average (hw : ∀ i, Law (w i)) {f : (I → Ω) → ℝ} {c : I → ℝ}
    (h : Influence c f) (i : I) : Influence c (averageAt w i f) := by
  intro k x y hxy
  rw [averageAt,averageAt,← vol_sub]
  refine ((hw i).mono (g := fun _ => c k) ?_).trans_eq ((hw i).const _)
  refine fun b => h k _ _ ?_
  intro j hj
  by_cases hji : j = i
  · subst j;simp
  simp only [update_of_ne hji,hxy j hj]
end V2

#print axioms V2.exchange
#print axioms V2.average_total
#print axioms V2.Reads.erase
#print axioms V2.Influence.average
end
end RegularityTowerHeight
