import Papers.RegularityTowerHeight.TwoCuts

/- v2 §5.1. Transport a fractional test and also the test of the whole pair. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X : Type*} [Fintype X] [DecidableEq X] {H : Cells X}
    {V W : X × X → ℝ} {A B μ ν x y : X → ℝ} {δ u v ε τ ζ m : ℝ}

structure Replacement (H : Cells X) (m τ : ℝ) (A μ : X → ℝ) : Prop where
  current : Law A
  parent : Law μ
  new_cap : ∀ i, A i ≤ 2*m * uniform X i
  old_cap : ∀ i, μ i ≤ m * uniform X i
  plan : Nonempty (BlockPlan (localMass H A) (localMass H μ) τ)

theorem compare_test (hA : Replacement H m τ A μ) (hB : Replacement H m τ B ν)
    (hw : Weak W V ζ) (hc : constantOn (blocks H H) V) (hv : Bounded V)
    (hx : Submass A u x) (hy : Submass B v y) :
    ∃ a b, Submass μ u a ∧ Submass ν v b ∧ (∑ i, a i) = ∑ i, x i ∧
      (∑ i, b i) = ∑ i, y i ∧
      |volume (tensor x y) W - volume (tensor a b) W| ≤ 2*τ + 5*m^2 * ζ := by
  obtain ⟨P⟩ := hA.plan
  obtain ⟨Q⟩ := hB.plan
  obtain ⟨a,z,ha,ea,_,hz,hz',ez⟩ := coupled_test hA.current hA.parent P hx.1
  obtain ⟨b,w,hb,eb,hw',hk,hk',ek⟩ := coupled_test hB.current hB.parent Q hy.1
  refine ⟨a,b,⟨ha,hx.2.trans_eq ea.symm⟩,⟨hb,hy.2.trans_eq eb.symm⟩,ea,eb,?_⟩
  exact two_cuts hw (fun i => ⟨(hx.1 i).1,(hx.1 i).2.trans (hA.new_cap i)⟩)
    (fun i => ⟨(hy.1 i).1,(hy.1 i).2.trans (hB.new_cap i)⟩)
    (fun i => ⟨(ha i).1,(ha i).2.trans (hA.old_cap i)⟩)
    (fun i => ⟨(hb i).1,(hb i).2.trans (hB.old_cap i)⟩)
    (coupled_step hc hv (fun i => (hx.1 i).1) (fun i => (ha i).1) hw' hz hk hz' hk' ea eb
      ((sum_le_sum fun i _ => (hx.1 i).2).trans_eq hA.current.total)
      ((sum_le_sum fun i _ => (hy.1 i).2).trans_eq hB.current.total) ez ek)

omit [DecidableEq X] in
theorem whole_test {a b : X → ℝ} (h : Law a) (ha : ∀ i, 0 ≤ b i ∧ b i ≤ a i)
    (he : ∑ i, b i = 1) : b = a := by
  funext i
  have hs := single_le_sum (s := univ) (f := fun k => a k - b k)
    (fun k _ => sub_nonneg.mpr (ha k).2) (mem_univ i)
  rw [sum_sub_distrib,h.total,he] at hs
  exact le_antisymm (ha i).2 (by change a i - b i ≤ 1 - 1 at hs;linarith)

theorem compare_mean (hA : Replacement H m τ A μ) (hB : Replacement H m τ B ν)
    (hw : Weak W V ζ) (hc : constantOn (blocks H H) V) (hv : Bounded V) :
    |volume (tensor A B) W - volume (tensor μ ν) W| ≤ 2*τ + 5*m^2 * ζ := by
  have ha : Submass A 1 A := ⟨fun i => ⟨hA.current.pos i,le_rfl⟩,hA.current.total.ge⟩
  have hb : Submass B 1 B := ⟨fun i => ⟨hB.current.pos i,le_rfl⟩,hB.current.total.ge⟩
  obtain ⟨a,b,ha',hb',ea,eb,ht⟩ := compare_test hA hB hw hc hv ha hb
  rw [whole_test hA.parent ha'.1 (ea.trans hA.current.total),
    whole_test hB.parent hb'.1 (eb.trans hB.current.total)] at ht
  exact ht
end V2

#print axioms V2.compare_test
#print axioms V2.whole_test
#print axioms V2.compare_mean
end
end RegularityTowerHeight
