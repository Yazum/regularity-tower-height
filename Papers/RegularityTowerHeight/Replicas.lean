import Papers.RegularityTowerHeight.Realization

/- Uniform replicas for a finite rational law, even if some types have zero mass. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
variable {A : Type*} [Fintype A]

def HasLaw {n : ℕ} (μ : A → ℝ) (X : Fin n → A) : Prop :=
  ∀ f : A → ℝ, (∑ i, f (X i)) = (n : ℝ) * ∑ a, μ a * f a

def Counts (μ : A → ℝ) (d : ℕ) : Prop :=
  ∃ c : A → ℕ, (∑ a, c a) = d ∧ ∀ a, (c a : ℝ) = d * μ a

theorem replicas {μ : A → ℝ} {n d : ℕ} (hc : Counts μ d) (hn : d ∣ n) :
    ∃ X : Fin n → A, HasLaw μ X := by
  classical
  obtain ⟨c,hs,hc⟩ := hc
  obtain ⟨k,rfl⟩ := hn
  let F := (a : A) × Fin (c a * k)
  have hcard : Fintype.card (Fin (d*k)) = Fintype.card F := by
    simp only [F,Fintype.card_fin,Fintype.card_sigma,← sum_mul,hs]
  let e : Fin (d*k) ≃ F := Fintype.equivOfCardEq hcard
  refine ⟨fun i => (e i).1,fun f => ?_⟩
  calc
    _ = ∑ t : F, f t.1 := Equiv.sum_comp e (fun t => f t.1)
    _ = ∑ a, ∑ _ : Fin (c a * k), f a := Fintype.sum_sigma _
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,hc,Nat.cast_mul]
      ring

theorem HasLaw.fiber {μ : A → ℝ} {n : ℕ} {X : Fin n → A} (h : HasLaw μ X)
    (hn : 0 < n) (a : A) [DecidableEq A] : mass (univ.filter fun i => X i = a) = μ a := by
  have hf := h (fun b => if b = a then 1 else 0)
  simp only [sum_boole,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] at hf
  unfold mass
  rw [hf,mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)]

/-- The internal obstruction quantifies over partitions of every uniform
extension, without requiring blocks to be unions of original types. -/
def Obstruction (μ : A → ℝ) (W : A → A → ℝ) (δ : ℝ) (M : ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ X : Fin n → A, HasLaw μ X →
    ∀ P, Regular (fun i j => W (X i) (X j)) δ P → M < P.parts.card

theorem lower_of_kernel {μ : A → ℝ} {W : A → A → ℝ} {d M : ℕ} {ε : ℝ}
    (hd : 0 < d) (hc : Counts μ d)
    (hs : ∀ a b, W a b = W b a) (hb : ∀ a b, 0 ≤ W a b ∧ W a b ≤ 1)
    (he : 0 < ε) (he' : 50*ε ≤ 1) (hM : 0 < M)
    (h : Obstruction μ W (50*ε) M) : M < R ε he := by
  apply lower_of_multiples he he' hM hd
  intro n hdiv hn
  obtain ⟨X,hx⟩ := replicas hc hdiv
  exact ⟨fun i j => W (X i) (X j),fun _ _ => hs _ _,fun _ _ => hb _ _,h n hn X hx⟩

#print axioms replicas
#print axioms HasLaw.fiber
#print axioms lower_of_kernel
end
end RegularityTowerHeight
