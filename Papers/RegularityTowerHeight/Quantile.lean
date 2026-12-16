import Papers.RegularityTowerHeight.PaperShores

/- §2.1. A quantile for every bounded measurable score, allowing atoms
and the endpoint masses. Only the level set itself can require splitting. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open MeasureTheory
open scoped Classical
namespace Shores

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def above (A : Set X) (f : X → ℝ) (t : ℝ) := {x | x ∈ A ∧ t < f x}

theorem quantile {A : Set X} (hA : MeasurableSet A) {f : X → ℝ} (hf : Measurable f)
    {c r : ℝ} (hc : 0 ≤ c) (hb : ∀ x, |f x| ≤ c) (hr : 0 ≤ r) (ht : r ≤ μ.real A) :
    ∃ t : ℝ, μ.real (above A f t) ≤ r ∧ r ≤ μ.real {x | x ∈ A ∧ t ≤ f x} := by
  let V := fun t => above A f t
  let D : Set ℝ := {t | -c ≤ t ∧ μ.real (V t) ≤ r}
  let t := sInf D
  have hd : D.Nonempty := by
    have he : V c = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun x hx => ((abs_le.mp (hb x)).2.not_gt hx.2)
    exact ⟨c,by linarith,by rw [he,measureReal_empty];exact hr⟩
  have hlo : BddBelow D := ⟨-c,fun _ h => h.1⟩
  have hm : Antitone V := fun _ _ h _ hx => ⟨hx.1,h.trans_lt hx.2⟩
  have h1 (y : ℝ) (hy : t < y) : μ.real (V y) ≤ r := by
    obtain ⟨a,ha,hl⟩ := exists_lt_of_csInf_lt hd hy
    exact (measureReal_mono (hm hl.le)).trans ha.2
  have h2 (y : ℝ) (hy : y < t) : r ≤ μ.real (V y) := by
    rcases lt_or_ge y (-c) with he | he
    · exact ht.trans (measureReal_mono fun x hx => ⟨hx,he.trans_le (abs_le.mp (hb x)).1⟩)
    exact le_of_not_gt fun h => hy.not_ge (csInf_le hlo (show y ∈ D from ⟨he,h.le⟩))
  let d := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hp (n) : 0 < d n := by unfold d;positivity
  have hm' : Antitone d := fun i j h => one_div_le_one_div_of_le (by positivity)
    (add_le_add (Nat.cast_le.mpr h) le_rfl)
  refine ⟨t,?_,?_⟩
  · let S := fun n => V (t + d n)
    have hs : Monotone S := fun i j h => hm (add_le_add le_rfl (hm' h))
    have he : above A f t = ⋃ n, S n := by
      ext x
      rw [Set.mem_iUnion]
      constructor
      · intro hx
        obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.2)
        exact ⟨n,hx.1,by unfold d;linarith⟩
      · rintro ⟨n,hn⟩
        exact ⟨hn.1,(lt_add_of_pos_right _ (hp n)).trans hn.2⟩
    rw [he]
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hr).mp
    rw [hs.measure_iUnion]
    exact iSup_le fun n => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hr).mpr
      (h1 _ (lt_add_of_pos_right _ (hp n)))
  · let S := fun n => V (t - d n)
    have hs : Antitone S := fun i j h => hm (sub_le_sub_left (hm' h) _)
    have he : {x | x ∈ A ∧ t ≤ f x} = ⋂ n, S n := by
      ext x
      rw [Set.mem_iInter]
      constructor
      · exact fun hx n => ⟨hx.1,(sub_lt_self _ (hp n)).trans_le hx.2⟩
      · intro hx
        refine ⟨(hx 0).1,le_of_not_gt fun h => ?_⟩
        obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
        have ha : t-d n < f x := (hx n).2
        unfold d at ha
        linarith
    have hms (n) : MeasurableSet (S n) :=
      hA.inter (measurableSet_lt measurable_const hf)
    rw [he]
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp
    rw [hs.measure_iInter (fun n => (hms n).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
    exact le_iInf fun n => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr
      (h2 _ (sub_lt_self _ (hp n)))

end Shores

#print axioms Shores.quantile
end
end RegularityTowerHeight
