import Papers.RegularityTowerHeight.Loss

/- U4. Replace the two representatives by their finest reported cells. The
result is a finite mixture of laws on the original vertex set. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {X Y Ω J : Type*} [Fintype X] [Fintype Y] [Fintype Ω] [Fintype J]

def imageMass (p : X → ℝ) (f : X → J) (j : J) :=
  ∑ x, if f x = j then p x else 0

theorem vol_image (p : X → ℝ) (f : X → J) (F : J → ℝ) :
    volume (imageMass p f) F = volume p (fun x => F (f x)) := by
  simp only [volume,imageMass,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem Law.image {p : X → ℝ} (h : Law p) (f : X → J) : Law (imageMass p f) := by
  refine ⟨fun j => sum_nonneg fun x _ => ?_,?_⟩
  · split
    · exact h.pos x
    · exact le_rfl
  · simpa only [volume,mul_one] using (vol_image p f (fun _ => 1)).trans (h.const _)

theorem mean₂_image (p : X → ℝ) (f : X → J) (F : J → J → ℝ) :
    mean₂ (imageMass p f) F = mean₂ p (fun x y => F (f x) (f y)) := by
  change volume (imageMass p f) (fun i => volume (imageMass p f) (F i)) = _
  simp_rw [vol_image]
  rfl

theorem mean₂_pair (p : Ω → ℝ) (F : Ω × X → Ω × X → ℝ) :
    mean₂ (tensor p (uniform X)) F =
      mean₂ p (fun s t => volume (uniform (X × X)) (fun z => F (s,z.1) (t,z.2))) := by
  change volume (tensor p (uniform X)) (fun i => volume (tensor p (uniform X)) (F i)) = _
  simp_rw [vol_product,unif_pair]
  change _ = volume p (fun s => volume p (fun t =>
    volume (uniform X) (fun y => volume (uniform X) (fun x => F (s,x) (t,y)))))
  apply congrArg (volume p)
  funext s
  rw [vol_comm (uniform X) p]
  apply congrArg (volume p)
  funext t
  exact vol_comm (uniform X) (uniform X) (fun x y => F (s,x) (t,y))

structure Mixture (p : J → ℝ) (K : J → X → ℝ) : Prop where
  law : Law p
  kernel : ∀ j, Law (K j)
  marginal : ∀ x, volume p (fun j => K j x) = uniform X x

def expense (W : X × Y → ℝ) (u v ε : ℝ) (p : J → ℝ) (q : Ω → ℝ)
    (K : J → X → ℝ) (H : Ω → Y → ℝ) :=
  volume p (fun i => volume q (fun j => loss W u v ε (K i) (H j)))

variable [DecidableEq X] [Nonempty X] {L r : ℕ} {p : Ω → ℝ} {a : Ω → Fin L → ℝ}
    {δ ξ b B : ℝ} {C : ℕ → Cells X} {W : X × X → ℝ}

abbrev Reports (Ω : Type*) (C : ℕ → Cells X) (L : ℕ) := Ω × (C (L-1)).parts

theorem compress_reports (hc : ∀ i, Finer (C (i+1)) (C i))
    (hp : Law p) (ha : ∀ s, Law (a s)) (W : X × X → ℝ) (δ : ℝ) :
    ∃ (q : Reports Ω C L → ℝ) (K : Reports Ω C L → X → ℝ), Mixture q K ∧
      expense W δ δ (δ/2) q q K K =
        mean₂ p (fun s t => volume (uniform (X × X)) (pairLoss C W δ (a s) (a t))) := by
  let P := C (L-1)
  choose rep hr using label_surj P
  let code := fun j : Ω × X => (j.1,label P j.2)
  let K := fun j : Reports Ω C L => posterior C (a j.1) (rep j.2)
  have hk (s : Ω) (x : X) : K (code (s,x)) = posterior C (a s) x :=
    posterior_code hc _ (hr (label P x))
  let q := imageMass (tensor p (uniform X)) code
  refine ⟨q,K,⟨(hp.prod (unifLaw X)).image code,
    fun j => posterior_law C (ha j.1) _,?_⟩,?_⟩
  · intro x
    unfold q
    rw [vol_image,vol_product]
    simp_rw [hk,posterior_marginal C (ha _) x]
    exact hp.const _
  · change mean₂ (imageMass (tensor p (uniform X)) code) (fun i j => loss W δ δ (δ/2) (K i) (K j)) = _
    rw [mean₂_image,mean₂_pair]
    simp_rw [hk]
    rfl

theorem report_bound (h : ∀ i, Ready W ξ (C i) (C (i+1))) (hw : Bounded W)
    (hξ : 0 ≤ ξ) (hs : ∀ z, W z.swap = W z)
    (ha : Shuffle p a r b B) (hb : 0 < b) (hδ : 0 < δ) (hB : 0 ≤ B) :
    ∃ (q : Reports Ω C L → ℝ) (K : Reports Ω C L → X → ℝ), Mixture q K ∧
      δ^6 * expense W δ δ (δ/2) q q K K ≤
        16 * δ^3 * ξ + 512 * δ^3 * deltaE C W L +
        524288 * δ^2 * B^2 * deltaE C W L := by
  obtain ⟨q,K,hq,he⟩ := compress_reports (Ready.nested h) ha.law (ha.slots hb) W δ
  exact ⟨q,K,hq,by rw [he]; exact total_loss h hw hξ hs ha hb hδ hB⟩

#print axioms compress_reports
#print axioms report_bound
end
end RegularityTowerHeight
