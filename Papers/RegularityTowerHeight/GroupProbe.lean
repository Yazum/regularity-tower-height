import Papers.RegularityTowerHeight.FiniteEvents

/- v2 (3.8)–(3.9). Group by old label and cancel the probe mass, including zero-mass tests. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
namespace V2
variable {X H : Type*} [Fintype X] [Fintype H] {w : X → ℝ} {τ p : ℝ}

def groupMass (w : X → ℝ) (f : X → H) (h : H) :=
  volume w (fun x => flag (f x = h))

def probe (w : X → ℝ) (f : X → H) (C : X → ℝ) (h : H) (x : X) :=
  w x * flag (f x = h) * C x

def probeMass (w : X → ℝ) (f : X → H) (C : X → ℝ) (h : H) :=
  ∑ x, probe w f C h x

theorem by_group (w : X → ℝ) (f : X → H) (C : X → ℝ) (G : H → ℝ) :
    volume w (fun x => C x * G (f x)) = ∑ h, probeMass w f C h * G h := by
  simp only [probeMass,probe,volume,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp [flag,mul_assoc]

omit [Fintype H] in
theorem probe_le (hw : ∀ x, 0 ≤ w x) (f : X → H) {C : X → ℝ} (hc : Bounded C) (h : H) :
    0 ≤ probeMass w f C h ∧ probeMass w f C h ≤ groupMass w f h := by
  have hh (x) := mul_nonneg (hw x) (flag_bounds (f x = h)).1
  exact ⟨sum_nonneg fun x _ => mul_nonneg (hh x) (hc x).1,
    sum_le_sum fun x _ => mul_le_of_le_one_right (hh x) (hc x).2⟩

theorem cancel_small (hw : ∀ x, 0 ≤ w x) (f : X → H) {C : X → ℝ} (hc : Bounded C)
    (G : H → ℝ) (hg : ∀ h, 0 ≤ G h)
    (ht : 0 < τ) (hp : 0 < p)
    (hm : ∀ h, groupMass w f h = 0 ∨ τ / p ≤ groupMass w f h) :
    volume w (fun x => C x * (G (f x) * (probeMass w f C (f x))⁻¹)) ≤
      p/τ * volume w (fun x => G (f x)) := by
  have he : volume w (fun x => G (f x)) = ∑ h, groupMass w f h * G h := by
    simpa only [probeMass,probe,groupMass,volume,mul_one,one_mul] using
      by_group w f (fun _ => 1) G
  rw [by_group w f C (fun h => G h * (probeMass w f C h)⁻¹),he,mul_sum]
  refine sum_le_sum fun h _ => ?_
  obtain ⟨h0,h1⟩ := probe_le hw f hc h
  by_cases hz : probeMass w f C h = 0
  · rw [hz,zero_mul]
    exact mul_nonneg (by positivity) (mul_nonneg (h0.trans h1) (hg h))
  have ht' := (hm h).resolve_left (ne_of_gt ((h0.lt_of_ne (Ne.symm hz)).trans_le h1))
  rw [mul_left_comm,mul_inv_cancel₀ hz,mul_one,← mul_assoc]
  refine le_mul_of_one_le_left (hg h) ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ ht]
  linarith only [(div_le_iff₀ hp).mp ht']
end V2

#print axioms V2.by_group
#print axioms V2.probe_le
#print axioms V2.cancel_small
end
end RegularityTowerHeight
