import Papers.RegularityTowerHeight.SiteDiagonal

/- §§3.4–3.5. Allocate disjoint uses to siteOrientation unordered pairs, or uniform residues on rectangles. -/
namespace RegularityTowerHeight
open Finset
noncomputable section
open scoped Classical
variable {J Ω : Type*} [Fintype J] [Fintype Ω] {w : Ω → ℝ} {s : ℕ} {ξ : ℝ}

theorem singleton_event (w : Ω → ℝ) (j : Ω) : event w (fun i => i = j) = w j := by
  simp [event,volume,flag]

theorem residue_sites {M : ℕ} (h : SiteBudget s ξ) (hm : 0 < M) (hms : M ≤ s) :
    ∃ a : Fin s → Fin s → Fin M, ∀ j, SiteBound (fun i k => a i k = j) (M:ℝ)⁻¹ ξ ∧
      SiteBound (fun i k => a k i = j) (M:ℝ)⁻¹ ξ := by
  letI : NeZero M := ⟨hm.ne'⟩
  obtain ⟨a,ha⟩ := rectangular_sites h (J := Fin M) (by simpa using hms)
    (unifLaw (Fin M)) (fun j i => i = j)
  simp only [singleton_event,uniform,Fintype.card_fin] at ha
  exact ⟨a,ha⟩

def siteLaw (α : J → ℝ) : Option (Bool × J) → ℝ
  | none => 1 - 2*∑ j, α j
  | some z => α z.2

theorem siteLaw_prob (α : J → ℝ) (ha : ∀ j, 0 ≤ α j) (ht : 2*∑ j, α j ≤ 1) :
    Law (siteLaw α) := by
  constructor
  · rintro (_|⟨b,j⟩)
    · exact sub_nonneg.mpr ht
    exact ha _
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [siteLaw]
  ring

def siteOrientation (a : Cell s → Option (Bool × J)) (j : J) (i k : Fin s) : Prop :=
  (i < k ∧ a (i,k) = some (true,j)) ∨ (k < i ∧ a (k,i) = some (false,j))

theorem symmetric_sites (h : SiteBudget s ξ) (hj : 2*Fintype.card J ≤ s)
    (α : J → ℝ) (ha : ∀ j, 0 ≤ α j) (ht : 2*∑ j, α j ≤ 1) :
    ∃ a : Cell s → Option (Bool × J), ∀ j, SiteBound (siteOrientation a j) (α j) ξ := by
  have hw := siteLaw_prob α ha ht
  obtain ⟨a,hb⟩ := site_selection h (J := Bool × J) (by simpa using hj)
    hw (fun j i => i = some j) (fun z => z.1 < z.2)
  simp only [singleton_event,siteLaw] at hb
  refine ⟨a,fun j => SiteErrors.join h (hb (true,j)) (hb (false,j)).transpose ?_ ?_⟩
  · rw [abs_of_nonneg (ha j)]
    have hu := (hw.event_bounds (fun i => i = some (true,j))).2
    rwa [singleton_event,siteLaw] at hu
  intro i k
  rcases lt_trichotomy i k with h1|h1|h1
  · simp [siteOrientation,h1,not_lt_of_ge h1.le,h1.ne,flag]
  · subst k
    simp [siteOrientation,flag]
  · simp [siteOrientation,h1,not_lt_of_ge h1.le,h1.ne',flag]

#print axioms residue_sites
#print axioms siteLaw_prob
#print axioms symmetric_sites
end
end RegularityTowerHeight
