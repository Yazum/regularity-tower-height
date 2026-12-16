import Papers.RegularityTowerHeight.SplitLaw

/- §5.2. Disintegrate the uniform measure on a finite partition. No equitability required. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {s t : Finset (Fin n)}

def blockLaw (s : Finset (Fin n)) (x : Fin n) := if x ∈ s then (#s : ℝ)⁻¹ else 0

theorem block_eval (s : Finset (Fin n)) (f : Fin n → ℝ) :
    volume (blockLaw s) f = (#s:ℝ)⁻¹ * ∑ x ∈ s, f x := by
  simp only [volume,blockLaw,ite_mul,zero_mul,← sum_filter]
  rw [show univ.filter (fun x => x ∈ s) = s by ext; simp,mul_sum]

theorem block_law (hs : s.Nonempty) : Law (blockLaw s) := by
  have hc : 0 < (#s:ℝ) := by exact_mod_cast card_pos.mpr hs
  refine ⟨fun x => by unfold blockLaw;split <;> positivity,?_⟩
  have h := block_eval s (fun _ => 1)
  simpa only [volume,mul_one,sum_const,nsmul_eq_mul,inv_mul_cancel₀ hc.ne'] using h

def partitionLaw (P : Cells (Fin n)) (hn : 0 < n) : SplitLaw (uniform (Fin n)) where
  Label := P.parts
  weight := fun s => mass s.val
  post := fun s => blockLaw s.val
  prior := ⟨fun _ => mass_nonneg _,(sum_attach P.parts mass).trans (sum_mass P hn)⟩
  conditional := fun s => block_law (P.nonempty_of_mem_parts s.property)
  marginal := by
    intro x
    unfold volume
    rw [sum_eq_single (label P x)]
    · have hc : 0 < ((P.part x).card : ℝ) := by
        exact_mod_cast card_pos.mpr ⟨x,P.mem_part (mem_univ x)⟩
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
      simp only [label,blockLaw,if_pos (P.mem_part (mem_univ x)),uniform,Fintype.card_fin,mass]
      field_simp
    · intro s _ h
      have hs : x ∉ s.val := fun hx => h (Subtype.ext (P.part_eq_of_mem s.property hx).symm)
      simp only [blockLaw,if_neg hs,mul_zero]
    · exact fun h => False.elim (h (mem_univ _))

theorem block_test (hs : s.Nonempty) {x : Fin n → ℝ} {u : ℝ} (hx : Submass (blockLaw s) u x) :
    ∃ f : Fin n → ℝ, Bounded f ∧ (#s:ℝ)*u ≤ ∑ i ∈ s, f i ∧
      (∑ i ∈ s, f i) = (#s:ℝ)*∑ i, x i ∧
      ∀ F : Fin n → ℝ, (∑ i ∈ s, f i * F i) = (#s:ℝ)*volume x F := by
  obtain ⟨f,hf,he⟩ := sub_test hx.1
  have hc : 0 < (#s:ℝ) := by exact_mod_cast card_pos.mpr hs
  have ht (F : Fin n → ℝ) : (∑ i ∈ s, f i * F i) = (#s:ℝ)*volume x F := by
    rw [← mul_inv_cancel_left₀ hc.ne' (∑ i ∈ s, f i * F i),← block_eval s (fun i => f i * F i)]
    simp only [volume,← mul_assoc,he]
  have hm := ht (fun _ => 1)
  simp only [volume,mul_one] at hm
  exact ⟨f,hf,(mul_le_mul_of_nonneg_left hx.2 hc.le).trans_eq hm.symm,hm,ht⟩

#print axioms block_law
#print axioms partitionLaw
#print axioms block_test
end
end RegularityTowerHeight
