import Papers.RegularityTowerHeight.BlockLaw
import Papers.RegularityTowerHeight.Clean
import Papers.RegularityTowerHeight.RegularPair

/- v2 §5.1. Read the test and the full mean at the true size of each balanced class. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {n : ℕ} {A B S T : Finset (Fin n)} {W : Fin n × Fin n → ℝ} {u v ε : ℝ}

def piece (A S : Finset (Fin n)) (x : Fin n) := if x ∈ S then (A.card:ℝ)⁻¹ else 0

theorem piece_total (A S : Finset (Fin n)) :
    ∑ x, piece A S x = (S.card:ℝ) / A.card := by
  simp only [piece,← sum_filter,show univ.filter (fun x => x ∈ S) = S by ext; simp,
    sum_const,nsmul_eq_mul,div_eq_mul_inv]

theorem piece_sub (ha : A.Nonempty) (hs : S ⊆ A) (h : u * A.card ≤ S.card) :
    Submass (blockLaw A) u (piece A S) := by
  have hc : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  refine ⟨fun i => ?_,by rw [piece_total,le_div_iff₀ hc];exact h⟩
  by_cases hi : i ∈ S
  · simp only [piece,blockLaw,if_pos hi,if_pos (hs hi),le_refl,and_true];positivity
  · rw [piece,if_neg hi];exact ⟨le_rfl,(block_law ha).pos _⟩

theorem piece_mean (A B S T : Finset (Fin n)) (hs : S.Nonempty) (ht : T.Nonempty) :
    volume (tensor (piece A S) (piece B T)) W =
      blockMean W S T * ((∑ x, piece A S x) * ∑ y, piece B T y) := by
  have hS : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hT : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr ht
  rw [piece_total,piece_total,vol_product]
  simp only [volume,piece,ite_mul,zero_mul,← sum_filter,
    show univ.filter (fun x => x ∈ S) = S by ext; simp,
    show univ.filter (fun x => x ∈ T) = T by ext; simp,← mul_sum]
  unfold blockMean
  rw [div_mul_div_comm,div_eq_mul_inv (_ * _),mul_inv]
  field_simp

theorem clean_of_regular (hu : 0 < u) (hv : 0 < v)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (h : regularPair W u v ε (blockLaw A) (blockLaw B)) : Clean W u v ε A B := by
  intro S hs T ht hS hT
  have hx := piece_sub ha hs hS
  have hy := piece_sub hb ht hT
  have h₁ : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have h₂ : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hb
  have hs' := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp ((mul_pos hu h₁).trans_le hS))
  have ht' := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp ((mul_pos hv h₂).trans_le hT))
  have he := piece_mean (W := W) A B A B ha hb
  change volume (tensor (blockLaw A) (blockLaw B)) W =
    blockMean W A B * ((∑ i, blockLaw A i)*(∑ i, blockLaw B i)) at he
  rw [(block_law ha).total,(block_law hb).total,one_mul,mul_one] at he
  have hh := h _ _ hx hy
  have hp := mul_pos (hu.trans_le hx.2) (hv.trans_le hy.2)
  rw [piece_mean A B S T hs' ht',he,← sub_mul,abs_mul,abs_of_pos hp] at hh
  exact le_of_mul_le_mul_right hh hp
end V2

#print axioms V2.piece_mean
#print axioms V2.clean_of_regular
end
end RegularityTowerHeight
