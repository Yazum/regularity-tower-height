import Papers.RegularityTowerHeight.WordTable

/- §3.2, eq:var. Masses are measured in the entire class, even when the site slice is small. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {J : Type*} [Fintype J] {p ζ τ : ℝ}
  (T : WordTable J n p ζ)

def WordTable.hit (α : J → ℝ) (x : Fin n) := ∑ i, α i * T.entry i x

theorem WordTable.hit_sum (α : J → ℝ) :
    ∑ x, T.hit α x = p*n*∑ i, α i := by
  unfold hit
  rw [sum_comm]
  simp_rw [← mul_sum,entry_sum,← sum_mul,mul_comm (∑ i, α i)]

theorem WordTable.hit_sq (α : J → ℝ) :
    ∑ x, (T.hit α x)^2 = ∑ i, ∑ j,
      α i * α j * ((T.row i ∩ T.row j).card:ℝ) := by
  simp only [hit,sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← T.entry_prod,mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem WordTable.hit_second {α : J → ℝ} (ha : ∀ i, 0 ≤ α i ∧ α i ≤ τ)
    (hp : 0 ≤ p) (hz : 0 ≤ ζ) :
    ∑ x, (T.hit α x)^2 ≤ p*n*τ*(∑ i, α i) + (1+ζ)*p^2*n*(∑ i, α i)^2 := by
  let c := (1+ζ)*p^2*n
  have hu (i j : J) : α i * α j * ((T.row i ∩ T.row j).card:ℝ) ≤
      (if i=j then p*n*τ*α i else 0) + c*α i*α j := by
    have h := (ha i).1
    by_cases hij : i = j
    · subst j
      rw [inter_self,T.size,if_pos rfl]
      have hc : 0 ≤ c := by unfold c; positivity
      exact (show α i * α i * (p*n) ≤ p*n*τ*α i by
        linarith only [mul_le_mul_of_nonneg_right (ha i).2 (show 0 ≤ α i*(p*n) by positivity)]).trans
        (le_add_of_nonneg_right (by positivity))
    rw [if_neg hij,zero_add]
    exact (mul_le_mul_of_nonneg_left (T.cross i j hij) (mul_nonneg h (ha j).1)).trans_eq
      (by unfold c;ring)
  rw [T.hit_sq]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hu i j).trans_eq ?_
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,← mul_sum,← sum_mul]
  unfold c
  ring

theorem WordTable.hit_variance {α : J → ℝ} (ha : ∀ i, 0 ≤ α i ∧ α i ≤ τ)
    (ht : 0 ≤ τ) (hd : (∑ i, α i) ≤ 1) (hp : 0 ≤ p) (hz : 0 ≤ ζ) :
    ∑ x, (T.hit α x - p*(∑ i, α i))^2 ≤ n*(p*τ + ζ*p^2) := by
  have hd' := sum_nonneg (s := univ) (fun i _ => (ha i).1)
  have hq := pow_le_one₀ hd' hd (n := 2)
  simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,hit_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [T.hit_second ha hp hz,
    mul_le_mul_of_nonneg_left hd (show 0 ≤ p*n*τ by positivity),
    mul_le_mul_of_nonneg_left hq (show 0 ≤ ζ*p^2*n by positivity)]

#print axioms WordTable.hit_sum
#print axioms WordTable.hit_second
#print axioms WordTable.hit_variance
end
end RegularityTowerHeight
