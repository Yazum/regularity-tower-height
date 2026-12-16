import Papers.RegularityTowerHeight.Layer

/- U2. A pointwise bound uniform over all tests after the shuffle. -/
namespace RegularityTowerHeight
open Finset
noncomputable section

def InLevels (r : ℕ) (b d : ℝ) := d = 0 ∨ ∃ j : Fin r, d = level b j

theorem InLevels.nonneg {r : ℕ} {b d : ℝ} (h : InLevels r b d) (hb : 0 < b) : 0 ≤ d := by
  rcases h with rfl | ⟨j,rfl⟩
  · exact le_rfl
  · exact (level_pos hb _).le

def charge (b d : ℝ) (j : ℕ) : ℝ := if d = level b j then d else 0

theorem charge_nonneg {b : ℝ} (hb : 0 < b) (d : ℝ) (j : ℕ) : 0 ≤ charge b d j := by
  unfold charge
  split
  · subst d; exact (level_pos hb _).le
  · exact le_rfl

def envelope (r : ℕ) (b d e : ℝ) (F : ℕ × ℕ → ℝ) :=
  ∑ p : Grid r r, charge b d p.1 * charge b e p.2 * smooth F (p.1,p.2)

theorem envelope_nonneg {b : ℝ} (hb : 0 < b) (r : ℕ) (d e : ℝ)
    {F : ℕ × ℕ → ℝ} (hF : ∀ p, 0 ≤ F p) : 0 ≤ envelope r b d e F :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (charge_nonneg hb _ _)
    (charge_nonneg hb _ _)) (smooth_nonneg hF _)

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

theorem charge_layer {μ f : X → ℝ} {ν g : Y → ℝ} {δ b d e : ℝ} {r : ℕ}
    (D : X × Y → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hδ : 0 < δ) (hb : 0 < b) (hd : InLevels r b d) (he : InLevels r b e)
    (hf : Bounded f) (hg : Bounded g)
    (hp : d * volume μ f ≤ δ) (hq : e * volume ν g ≤ δ) :
    (d * e * |integral₂ μ ν D f g|)^2 ≤
      (d * volume μ f + e * volume ν g) *
        (δ * envelope r b d e (profile μ ν D (δ/b))) := by
  have hsum := add_nonneg (mul_nonneg (hd.nonneg hb) (volume_nonneg hμ hf))
    (mul_nonneg (he.nonneg hb) (volume_nonneg hν hg))
  have hF := profile_nonneg μ ν D (δ/b)
  have h0 := mul_nonneg hsum (mul_nonneg hδ.le (envelope_nonneg hb r d e hF))
  rcases hd with rfl | ⟨i,rfl⟩
  · simpa only [zero_mul,zero_pow (by decide : 2 ≠ 0)] using h0
  rcases he with rfl | ⟨j,rfl⟩
  · simpa only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0)] using h0
  refine (layer_estimate D hμ hν hδ hb i j hf hg hp hq).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hδ.le) hsum)
  have h := single_le_sum (s := univ)
    (f := fun p : Grid r r => charge b (level b i) p.1 * charge b (level b j) p.2 *
      smooth (profile μ ν D (δ/b)) (p.1,p.2))
    (fun _ _ => mul_nonneg (mul_nonneg (charge_nonneg hb _ _) (charge_nonneg hb _ _))
      (smooth_nonneg hF _)) (mem_univ (i,j))
  simpa only [envelope,charge,ite_true] using h

def Admissible (μ : I → X → ℝ) (δ : ℝ) (d : I → ℝ) (f : I → X → ℝ) :=
  (∀ i, Bounded (f i)) ∧ (∑ i, d i * volume (μ i) (f i)) ≤ δ

def response (μ : I → X → ℝ) (ν : I → Y → ℝ) (D : I → X × Y → ℝ)
    (d e : I → ℝ) (f : I → X → ℝ) (g : I → Y → ℝ) :=
  ∑ i, d i * e i * |integral₂ (μ i) (ν i) (D i) (f i) (g i)|

def supremumResponse (μ : I → X → ℝ) (ν : I → Y → ℝ) (D : I → X × Y → ℝ)
    (δ : ℝ) (d e : I → ℝ) :=
  sSup {y : ℝ | ∃ f g, Admissible μ δ d f ∧ Admissible ν δ e g ∧
    y = response μ ν D d e f g}

def control (μ : I → X → ℝ) (ν : I → Y → ℝ) (D : I → X × Y → ℝ)
    (δ b : ℝ) (r : ℕ) (d e : I → ℝ) :=
  2 * δ^2 * ∑ i, envelope r b (d i) (e i) (profile (μ i) (ν i) (D i) (δ/b))

variable {μ : I → X → ℝ} {ν : I → Y → ℝ} (D : I → X × Y → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hν : ∀ i y, 0 ≤ ν i y)
    {δ b : ℝ} {r : ℕ} {d e : I → ℝ} (hδ : 0 < δ) (hb : 0 < b)
    (hd : ∀ i, InLevels r b (d i)) (he : ∀ i, InLevels r b (e i))

include hμ hν hδ hb hd he in
theorem response_sq {f : I → X → ℝ} {g : I → Y → ℝ}
    (hf : Admissible μ δ d f) (hg : Admissible ν δ e g) :
    (response μ ν D d e f g)^2 ≤ control μ ν D δ b r d e := by
  let P := fun i => d i * volume (μ i) (f i)
  let Q := fun i => e i * volume (ν i) (g i)
  let E := fun i => envelope r b (d i) (e i) (profile (μ i) (ν i) (D i) (δ/b))
  have hp (i : I) : 0 ≤ P i := mul_nonneg ((hd i).nonneg hb) (volume_nonneg (hμ i) (hf.1 i))
  have hq (i : I) : 0 ≤ Q i := mul_nonneg ((he i).nonneg hb) (volume_nonneg (hν i) (hg.1 i))
  have hE (i : I) : 0 ≤ δ * E i :=
    mul_nonneg hδ.le (envelope_nonneg hb _ _ _ (profile_nonneg _ _ _ _))
  have hsum : ∑ i, (P i + Q i) ≤ 2 * δ := by
    rw [sum_add_distrib,two_mul]
    exact add_le_add hf.2 hg.2
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => add_nonneg (hp i) (hq i))
    (fun i _ => hE i) (fun i _ => charge_layer (D i) (hμ i) (hν i) hδ hb (hd i) (he i)
      (hf.1 i) (hg.1 i) ((single_le_sum (fun j _ => hp j) (mem_univ i)).trans hf.2)
      ((single_le_sum (fun j _ => hq j) (mem_univ i)).trans hg.2))).trans ?_
  refine (mul_le_mul_of_nonneg_right hsum (sum_nonneg fun i _ => hE i)).trans_eq ?_
  change 2 * δ * (∑ i, δ * E i) = 2 * δ^2 * ∑ i, E i
  rw [← mul_sum]
  ring

include hμ hν hδ hb hd he in
theorem supremum_bound :
    (supremumResponse μ ν D δ d e)^2 ≤ control μ ν D δ b r d e := by
  let S := {y : ℝ | ∃ f g, Admissible μ δ d f ∧ Admissible ν δ e g ∧
    y = response μ ν D d e f g}
  have hS (y : ℝ) (hy : y ∈ S) : y^2 ≤ control μ ν D δ b r d e := by
    obtain ⟨f,g,hf,hg,rfl⟩ := hy
    exact response_sq D hμ hν hδ hb hd he hf hg
  have hzero : (0:ℝ) ∈ S := by
    refine ⟨0,0,?_,?_,?_⟩
    · exact ⟨fun _ _ => ⟨le_rfl,zero_le_one⟩,by simpa [volume] using hδ.le⟩
    · exact ⟨fun _ _ => ⟨le_rfl,zero_le_one⟩,by simpa [volume] using hδ.le⟩
    · simp [response,integral₂,dot,tensor]
  have hn : 0 ≤ control μ ν D δ b r d e := (sq_nonneg _).trans (hS _ hzero)
  have hu : ∀ y ∈ S, y ≤ Real.sqrt (control μ ν D δ b r d e) :=
    fun y hy => Real.le_sqrt_of_sq_le (hS y hy)
  have hlo : 0 ≤ sSup S := le_csSup ⟨_,hu⟩ hzero
  exact (Real.le_sqrt hlo hn).mp (csSup_le ⟨_,hzero⟩ hu)

#print axioms response_sq
#print axioms supremum_bound
end
end RegularityTowerHeight
