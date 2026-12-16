import Mathlib.Data.Fin.Embedding
import Papers.RegularityTowerHeight.Draw
import Papers.RegularityTowerHeight.Shores

/- §5.2. Realize rectangular tables by one simultaneous choice on equal shores. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace Shores
variable {n : ℕ}

def binary (G : Fin n → Fin n → Bool) : Table n := fun i j => bit (G i j)

/-- Put the whole rectangle strictly above the diagonal of an ambient square. -/
theorem binary_approximation (D : Table n) (hd : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    {ξ : ℝ} (hξ : 0 < ξ) (hsmall : ξ ≤ 1) (hn : 1 ≤ (n : ℝ)) (hbig : 192 < ξ^2*n) :
    ∃ G : Fin n → Fin n → Bool, Close D (binary G) ξ := by
  have hn' : 1 ≤ n := by exact_mod_cast hn
  haveI : Nonempty (Fin n) := ⟨⟨0,hn'⟩⟩
  let l : Fin n ↪ Fin (n+n) := Fin.castAddEmb n
  let r : Fin n ↪ Fin (n+n) := Fin.natAddEmb n
  have hl (i : Fin n) : Function.invFun l (l i) = i := Function.leftInverse_invFun l.injective i
  have hr (j : Fin n) : Function.invFun r (r j) = j := Function.leftInverse_invFun r.injective j
  have hlt (i j : Fin n) : l i < r j := by
    change i.val < n + j.val
    omega
  let E : Table (n+n) := fun i j => D (Function.invFun l i) (Function.invFun r j)
  obtain ⟨a,ha⟩ := upper_choice E (fun _ _ => hd _ _) hξ hsmall
    (by rw [Nat.cast_add];linarith) (by rw [Nat.cast_add];linarith)
  refine ⟨fun i j => a (l i,r j),close_of_rectangles ?_⟩
  intro s t
  have h := ha (s.map l) (t.map r)
  simp only [sum_map,upper,hlt,if_true,E,hl,hr,Nat.cast_add] at h
  exact h.le.trans_eq (by ring)

theorem binary_full (G : Fin n → Fin n → Bool) (s t : Finset (Fin n)) :
    RegularityTowerHeight.density (binary G) s t (fun _ => 1) (fun _ => 1) =
      edgeMean G s t := by
  simp only [RegularityTowerHeight.density,rect,one_mul,sum_const,nsmul_eq_mul,mul_one]
  rfl

end Shores

#print axioms Shores.binary_approximation
#print axioms Shores.binary_full
end
end RegularityTowerHeight
