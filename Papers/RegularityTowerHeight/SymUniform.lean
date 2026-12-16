import Papers.RegularityTowerHeight.Recode
import Papers.RegularityTowerHeight.CutException

/- v2 §§1.4, 2.4. Uniformize a finite observation, and symmetrize with no additional cut cost. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
open MeasureTheory Shores
namespace Measured
variable {X J : Type*} [MeasurableSpace X] [Fintype J]
    {μ : Measure X} [IsProbabilityMeasure μ] {W V : X × X → ℝ}
    {D : J × J → ℝ} {ξ : ℝ}

def sym (D : J × J → ℝ) (z : J × J) := (D z + D z.swap)/2

omit [Fintype J] in
theorem sym_bounds (h : Bounded D) : Bounded (sym D) := by
  intro z
  unfold sym
  constructor <;> linarith only [h z,h z.swap]

omit [Fintype J] in
theorem symmetric (D : J × J → ℝ) (z : J × J) : sym D z.swap = sym D z := by
  simp only [sym,Prod.swap_swap,add_comm]

theorem close_sym (hs : ∀ z, W z.swap = W z) (hV : Kernel V)
    (h : Close μ μ W V ξ) : Close μ μ W (sym V) ξ := by
  intro S T hS hT
  have h₂ := h T S hT hS
  rw [← edge_flip μ μ W T S,← edge_flip μ μ V T S] at h₂
  simp only [hs] at h₂
  have he : edges μ μ (sym V) S T =
      (edges μ μ V S T + edges μ μ (fun z => V z.swap) S T)/2 := by
    unfold edges sym
    rw [integral_div,MeasureTheory.integral_add
      (bounded_int hV.meas hV.bounds _).integrableOn
      (bounded_int hV.flip.meas hV.flip.bounds _).integrableOn]
  rw [he]
  exact abs_le.mpr ⟨by linarith only [abs_le.mp (h S T hS hT),abs_le.mp h₂],
    by linarith only [abs_le.mp (h S T hS hT),abs_le.mp h₂]⟩

theorem pull_kernel {π : X → J} (hπ : Visible π) (hD : Bounded D) :
    Kernel (pull D π π) :=
  ⟨((hπ.pair hπ).test hD).1,fun _ => hD _⟩

theorem approximate_uniform {π : X → J} [Nonempty J] (hμ : Divisible μ)
    (hπ : Visible π) (hd : Bounded D) (ht : 0 < ξ) :
    ∃ (N : ℕ) (_ : NeZero N) (f : X → Fin N) (M : Fin N × Fin N → ℝ),
      Visible f ∧ (∀ i, lump μ f Set.univ i = uniform (Fin N) i) ∧ Bounded M ∧
        Close μ μ (pull D π π) (pull M f f) ξ := by
  let p := lump μ π Set.univ
  have hp : Law p := ⟨fun _ => measureReal_nonneg,
    (label_size hπ _ MeasurableSet.univ).trans probReal_univ⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (2*(Fintype.card J:ℝ)/ξ)
  have hm' : (0:ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hm₀ : 0 < m := by exact_mod_cast hm'
  obtain ⟨E,g,B,hB,hb,he⟩ := recode hμ hπ hm₀
  let e : Colour m p ≃ Fin m := Fintype.equivFinOfCardEq (colour_count hp m)
  let f := fun x => e (E.key x)
  let M := fun z : Fin m × Fin m => D (g (e.symm z.1),g (e.symm z.2))
  have hf' (i) : {x | f x = i} = {x | E.key x = e.symm i} := by
    ext x;exact e.apply_eq_iff_eq_symm_apply
  have hf : Visible f := fun i => by rw [hf']; exact E.visible _
  have hM : Bounded M := fun _ => hd _
  refine ⟨m,⟨hm₀.ne'⟩,f,M,hf,?_,hM,?_⟩
  · intro i
    have hs : fibre f Set.univ i = {x | f x = i} := by ext; simp [fibre]
    rw [lump,hs,hf',E.equal,uniform,Fintype.card_fin,one_div]
  have hc : Close μ μ (pull D π π) (pull M f f) (μ.real B + μ.real B) :=
    cut_exception hB hB (pull_kernel hπ hd) (pull_kernel hf hM) (by
      intro x hx y hy
      simp only [pull,M,f,e.symm_apply_apply,he x hx,he y hy])
  intro S T hS hT
  refine (hc S T hS hT).trans ((add_le_add hb hb).trans ?_)
  rw [← two_mul,← mul_div_assoc,div_le_iff₀ hm']
  linarith only [(div_lt_iff₀ ht).mp hm]
end Measured
end V2

#print axioms V2.Measured.sym_bounds
#print axioms V2.Measured.symmetric
#print axioms V2.Measured.close_sym
#print axioms V2.Measured.pull_kernel
#print axioms V2.Measured.approximate_uniform
end
end RegularityTowerHeight
