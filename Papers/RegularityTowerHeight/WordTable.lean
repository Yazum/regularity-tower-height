import Papers.RegularityTowerHeight.WordChoice

/- §3.2. One fixed constant-weight word table for all subsequent partitions. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
open Real
variable {n k : ℕ} {J : Type*} {p ζ : ℝ}

structure WordTable (J : Type*) (n : ℕ) (p ζ : ℝ) where
  row : J → Finset (Fin n)
  size : ∀ j, ((row j).card:ℝ) = p*n
  cross : ∀ i j, i ≠ j → ((row i ∩ row j).card:ℝ) ≤ (1+ζ)*p^2*n

theorem word_table [Fintype J] (hk : (k:ℝ) = p*n) (hp : 0 < p) (hp' : p ≤ 1/2)
    (hz : 0 < ζ) (hz' : ζ ≤ 1)
    (hcard : (Fintype.card J:ℝ)+1 < exp (n*(ζ*p^2/8)^2)) :
    Nonempty (WordTable J n p ζ) := by
  have build (F : Finset J) : ∃ T : J → Finset (Fin n), (∀ i, (T i).card ≤ k) ∧
      (∀ i ∈ F, (T i).card = k) ∧
      ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ((T i ∩ T j).card:ℝ) ≤ (1+ζ)*p^2*n := by
    induction F using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨T,ht,he,hr⟩ := ih
      obtain ⟨S,hs,h⟩ := next_word T ht hk hp hp' hz hz' hcard
      refine ⟨fun i => if i = a then S else T i,fun i => ?_,fun i hi => ?_,?_⟩
      all_goals dsimp only
      · split
        · exact hs.le
        · exact ht i
      · split
        · exact hs
        next hia => exact he i ((mem_insert.mp hi).resolve_left hia)
      intro i hi j hj hij
      by_cases hia : i = a
      · have hja : j ≠ a := fun hj' => hij (hia.trans hj'.symm)
        rw [if_pos hia,if_neg hja,inter_comm]
        exact h j
      rw [if_neg hia]
      split
      · exact h i
      next hja =>
        exact hr i ((mem_insert.mp hi).resolve_left hia)
          j ((mem_insert.mp hj).resolve_left hja) hij
  obtain ⟨T,_,he,hr⟩ := build univ
  exact ⟨⟨T,fun j => by rw [he j (mem_univ j),hk],
    fun i j => hr i (mem_univ i) j (mem_univ j)⟩⟩

def WordTable.entry (T : WordTable J n p ζ) (i : J) (x : Fin n) : ℝ :=
  if x ∈ T.row i then 1 else 0

theorem WordTable.entry_sum (T : WordTable J n p ζ) (i : J) :
    ∑ x, T.entry i x = p*n := by
  simp only [entry,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [show univ.filter (fun x => x ∈ T.row i) = T.row i by ext; simp,T.size]

theorem WordTable.entry_prod (T : WordTable J n p ζ) (i j : J) :
    ∑ x, T.entry i x * T.entry j x = ((T.row i ∩ T.row j).card:ℝ) := by
  have he (x : Fin n) : T.entry i x * T.entry j x =
      if x ∈ T.row i ∩ T.row j then 1 else 0 := by
    simp only [entry,mem_inter]
    split_ifs <;> simp_all
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [show univ.filter (fun x => x ∈ T.row i ∩ T.row j) = T.row i ∩ T.row j by ext; simp]

#print axioms word_table
#print axioms WordTable.entry_sum
#print axioms WordTable.entry_prod
end
end RegularityTowerHeight
