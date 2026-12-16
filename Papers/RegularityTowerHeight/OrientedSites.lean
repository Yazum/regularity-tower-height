import Papers.RegularityTowerHeight.SiteChoice

/- v2 §4.1. Put the transposed value on the reversed sites and one half on all unused pairs. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {Z F : Type*} {s : ℕ}
    (a : Cell s → Option (Bool × F)) (z : Z → Fin s) (v : F → Z → Z → ℝ)

def orientHalf (c : Option (Bool × F)) (x y : Z) : ℝ :=
  match c with
  | none => 1/2
  | some (true,j) => v j x y
  | some (false,j) => v j y x

def orient (p : Z × Z) : ℝ :=
  if z p.1 < z p.2 then orientHalf v (a (z p.1,z p.2)) p.1 p.2
  else if z p.2 < z p.1 then orientHalf v (a (z p.2,z p.1)) p.2 p.1
  else 1/2

theorem orient_bounded (h : ∀ j x y, 0 ≤ v j x y ∧ v j x y ≤ 1) :
    Bounded (orient a z v) := by
  have hh (c) (x y : Z) : 0 ≤ orientHalf v c x y ∧ orientHalf v c x y ≤ 1 := by
    rcases c with _ | ⟨_|_,j⟩
    · norm_num [orientHalf]
    · exact h _ _ _
    · exact h _ _ _
  intro p
  unfold orient
  split_ifs <;> first | exact hh _ _ _ | norm_num

theorem orient_symm (p : Z × Z) : orient a z v p.swap = orient a z v p := by
  rcases p with ⟨x,y⟩
  rcases lt_trichotomy (z x) (z y) with h | h | h
  · simp [orient,h,not_lt_of_ge h.le]
  · simp [orient,h]
  simp [orient,h,not_lt_of_ge h.le]

theorem orient_read {j : F} {x y : Z} (h : siteOrientation a j (z x) (z y)) :
    orient a z v (x,y) = v j x y := by
  rcases h with ⟨h,hj⟩|⟨h,hj⟩
  · simp [orient,h,hj,orientHalf]
  simp [orient,h,hj,orientHalf,not_lt_of_ge h.le]

theorem orient_unique {j k : F} {x y : Fin s} (h : siteOrientation a j x y)
    (h' : siteOrientation a k x y) : j = k := by
  rcases h with ⟨h,hj⟩|⟨h,hj⟩ <;> rcases h' with ⟨h',hk⟩|⟨h',hk⟩
  · simpa using hj.symm.trans hk
  · exact (h.not_ge h'.le).elim
  · exact (h.not_ge h'.le).elim
  simpa using hj.symm.trans hk

theorem orient_sum {I : Type*} [Fintype I] {f : I → F} (hf : Function.Injective f)
    (x y : Fin s) : ∑ i, flag (siteOrientation a (f i) x y) ≤ 1 := by
  by_cases h : ∃ i, siteOrientation a (f i) x y
  · obtain ⟨j,hj⟩ := h
    rw [sum_eq_single j]
    · exact (flag_bounds _).2
    · intro i _ hi
      have he : ¬siteOrientation a (f i) x y := fun he => hi (hf (orient_unique a he hj))
      simp [flag,he]
    simp
  push Not at h
  simp [flag,h]
end V2

#print axioms V2.orient_bounded
#print axioms V2.orient_symm
#print axioms V2.orient_read
#print axioms V2.orient_sum
end
end RegularityTowerHeight
