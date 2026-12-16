import Papers.RegularityTowerHeight.EdgeChoice
import Papers.RegularityTowerHeight.ShoreDraw
import Papers.RegularityTowerHeight.Realization

/- v2 §5.2. Use independent edges on the actual rectangle or one draw per unordered pair, with zero diagonal. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {n : ℕ} {ξ : ℝ}

def inCut (u : CutPair n) (e : Cell n) := flag (e.1 ∈ u.1 ∧ e.2 ∈ u.2)

theorem cut_restrict (D : Table n) (s t : Finset (Fin n)) (z : Cell n → Bool)
    (C : Cell n → ℝ) :
    cutSum D (fun e => inCut (s,t) e * C e) z =
      ∑ i ∈ s, ∑ j ∈ t, C (i,j)*(D i j - bit (z (i,j))) := by
  simp only [cutSum,inCut,flag,ite_mul,one_mul,zero_mul]
  rw [← sum_filter,show univ.filter (fun e : Cell n => e.1 ∈ s ∧ e.2 ∈ t) = s ×ˢ t
    by ext;simp,sum_product]

theorem rectangular_draw (D : Table n) (hd : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    (hx : 0 < ξ) (hn : 1 ≤ (n:ℝ)) (hξ : 192 < ξ^2*n) :
    ∃ G : Fin n → Fin n → Bool, Close D (Shores.binary G) ξ := by
  have hc (u : CutPair n) (e) : |inCut u e| ≤ 2 :=
    (abs_of_nonneg (flag_bounds _).1).trans_le ((flag_bounds _).2.trans (by norm_num))
  obtain ⟨z,hz⟩ := draw_edges D hd inCut hc hx hn hξ
  refine ⟨fun i j => z (i,j),close_of_rectangles ?_⟩
  intro s t
  have he : cutSum D (inCut (s,t)) z = ∑ i ∈ s, ∑ j ∈ t, (D i j - bit (z (i,j))) := by
    simpa only [mul_one,one_mul] using cut_restrict D s t z (fun _ => 1)
  have h := hz (s,t)
  rw [he] at h
  exact h.le.trans (half_le_self (by positivity))

def symmetricCut (u : CutPair n) (e : Cell n) :=
  inCut u e * flag (e.1 < e.2) + inCut u.swap e * flag (e.1 < e.2)

theorem upper_read (D : Table n) (s t : Finset (Fin n)) (z : Cell n → Bool) :
    cutSum D (fun e => inCut (s,t) e * flag (e.1 < e.2)) z =
      ∑ i ∈ s, ∑ j ∈ t, upper D i j (z (i,j)) := by
  rw [cut_restrict D s t z (fun e => flag (e.1 < e.2))]
  simp [flag,upper]

theorem symmetric_draw (D : Table n) (hsym : ∀ i j, D i j = D j i)
    (hd : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    (hx : 0 < ξ) (hn : 1 ≤ (n:ℝ)) (hξ : 192 < ξ^2*n) (hdiag : 2 ≤ ξ*n) :
    ∃ G : SimpleGraph (Fin n), Close D (adjEntry G) ξ := by
  obtain ⟨z,hz⟩ := draw_edges D hd symmetricCut (by
    intro u e
    unfold symmetricCut inCut flag
    split_ifs <;> norm_num) hx hn hξ
  refine ⟨realize z,close_of_rectangles ?_⟩
  intro s t
  have he : cutSum D (symmetricCut (s,t)) z =
      (∑ i ∈ s, ∑ j ∈ t, upper D i j (z (i,j))) +
      ∑ i ∈ s, ∑ j ∈ t, upper D j i (z (j,i)) := by
    conv_rhs => rhs;rw [sum_comm]
    rw [← upper_read,← upper_read]
    simp only [cutSum,symmetricCut,Prod.swap_prod_mk,add_mul,sum_add_distrib]
  have h := hz (s,t)
  rw [he] at h
  simp_rw [entry_identity D hsym z,sum_add_distrib]
  refine (abs_add_le ..).trans ((add_le_add h.le (diagonal_error D hd s t)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hdiag (Nat.cast_nonneg (α := ℝ) n)]
end V2

#print axioms V2.rectangular_draw
#print axioms V2.symmetric_draw
end
end RegularityTowerHeight
