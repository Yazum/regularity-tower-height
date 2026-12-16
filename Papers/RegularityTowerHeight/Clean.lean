import Papers.RegularityTowerHeight.RoomTransfer

/- U5. Recover ordinary relative subset tests and compare the tested
mean and the full mean through the same centre. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
  {W : X × X → ℝ} {u v ε : ℝ} {A B S T : Finset X}

def blockMean (W : X × X → ℝ) (A B : Finset X) :=
  (∑ x ∈ A, ∑ y ∈ B, W (x,y)) / ((A.card:ℝ) * B.card)

def Clean (W : X × X → ℝ) (u v ε : ℝ) (A B : Finset X) :=
  ∀ S ⊆ A, ∀ T ⊆ B, u * A.card ≤ S.card → v * B.card ≤ T.card →
    |blockMean W S T - blockMean W A B| ≤ ε

theorem actual_vol (m : ℕ) (S : Finset X) (F : X → ℝ) :
    volume (actual m S) F = unitMass X m * ∑ x ∈ S, F x := by
  simp only [volume,actual,ite_mul,zero_mul,← sum_filter,
    show univ.filter (fun t => t ∈ S) = S by ext; simp,mul_sum]

theorem read_mean (m : ℕ) (W : X × X → ℝ) (S T : Finset X) (c : ℝ)
    (hS : 0 < ∑ t, actual m S t) (hT : 0 < ∑ t, actual m T t) :
    volume (tensor (actual m S) (actual m T)) (fun z => W z - c) =
      (blockMean W S T - c) * ((∑ t, actual m S t) * ∑ t, actual m T t) := by
  have hs : (S.card:ℝ) ≠ 0 := by
    rw [actual_mass] at hS
    exact left_ne_zero_of_mul hS.ne'
  have ht : (T.card:ℝ) ≠ 0 := by
    rw [actual_mass] at hT
    exact left_ne_zero_of_mul hT.ne'
  rw [vol_product,actual_vol]
  simp_rw [actual_vol,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [blockMean,actual_mass,actual_mass]
  field_simp

theorem big_submass (hA : 1/2 ≤ ∑ t, actual m A t) (hu : 0 < u)
    (h : S ⊆ A) (hs : (4*u) * A.card ≤ S.card) : Submass (actual m A) (2*u) (actual m S) := by
  refine ⟨fun t => ⟨(actual_sub m S t).1,actual_mono m h t⟩,?_⟩
  rw [actual_mass] at hA ⊢
  linarith only [mul_le_mul_of_nonneg_left hA hu.le,
    mul_le_mul_of_nonneg_right hs (unitMass_nonneg X m)]

theorem clean_of_room (hA : 1/2 ≤ ∑ t, actual m A t) (hB : 1/2 ≤ ∑ t, actual m B t)
    (hu : 0 < u) (hv : 0 < v) (hu' : 4*u ≤ 1) (hv' : 4*v ≤ 1)
    (h : Room W (2*u) (2*v) (2*ε) (actual m A) (actual m B)) :
    Clean W (4*u) (4*v) (4*ε) A B := by
  obtain ⟨c,_,hc⟩ := h
  have hmean (S T : Finset X) (hs : S ⊆ A) (ht : T ⊆ B)
      (hs' : (4*u) * A.card ≤ S.card) (ht' : (4*v) * B.card ≤ T.card) :
      |blockMean W S T - c| ≤ 2*ε := by
    have hx := big_submass hA hu hs hs'
    have hy := big_submass hB hv ht ht'
    have h1 := lt_of_lt_of_le (by positivity : 0 < 2*u) hx.2
    have h2 := lt_of_lt_of_le (by positivity : 0 < 2*v) hy.2
    have he := hc _ _ hx hy
    rw [read_mean _ _ _ _ _ h1 h2,abs_mul,abs_of_pos (mul_pos h1 h2)] at he
    exact le_of_mul_le_mul_right he (mul_pos h1 h2)
  intro S hs T ht hs' ht'
  have h₁ := hmean S T hs ht hs' ht'
  have h₂ := hmean A B (Subset.refl _) (Subset.refl _)
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hu')
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hv')
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ c _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

omit [Fintype X] [DecidableEq X] in
theorem Clean.weaken {a b e : ℝ} (h : Clean W u v ε A B)
    (h1 : u ≤ a) (h2 : v ≤ b) (h3 : ε ≤ e) : Clean W a b e A B := by
  intro S hs T ht hs' ht'
  exact (h S hs T ht ((mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans hs')
    ((mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)).trans ht')).trans h3

#print axioms read_mean
#print axioms clean_of_room
end
end RegularityTowerHeight
