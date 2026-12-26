module

public import Mathlib

@[expose] public section

/-! A quantitative independence lemma for product measures. -/
open MeasureTheory ProbabilityTheory Set
namespace PopaMixing

variable {ι D : Type*} [MeasurableSpace D]

open Classical in
/-- Replace the coordinates in `A` by the default value. -/
noncomputable def mask (d : D) (A : Set ι) (ω : ι → D) : ι → D := fun i => if i ∈ A then d else ω i

lemma mask_mem {d : D} {A : Set ι} {ω : ι → D} {i} (h : i ∈ A) : mask d A ω i = d := by simp [mask, h]
lemma mask_not_mem {d : D} {A : Set ι} {ω : ι → D} {i} (h : i ∉ A) : mask d A ω i = ω i := by
  simp [mask, h]

lemma measurable_mask' (d : D) (A : Set ι) :
    Measurable[⨆ i ∈ Aᶜ, MeasurableSpace.comap (fun ω : ι → D => ω i) inferInstance]
      (mask d A : (ι → D) → ι → D) := by
  refine (@measurable_pi_iff _ _ _ (_) _ _).2 fun i => ?_
  by_cases h : i ∈ A
  · have : (fun ω : ι → D => mask d A ω i) = fun _ => d := by ext ω; exact mask_mem h
    rw [this]; exact @measurable_const _ _ _ (_) _
  · have : (fun ω : ι → D => mask d A ω i) = fun ω => ω i := by ext ω; exact mask_not_mem h
    rw [this]
    exact Measurable.mono (comap_measurable _)
      (le_iSup₂_of_le (f := fun i (_ : i ∈ Aᶜ) => MeasurableSpace.comap (fun ω : ι → D => ω i) inferInstance) i h le_rfl) le_rfl

lemma measurable_mask (d : D) (A : Set ι) : Measurable (mask d A : (ι → D) → ι → D) :=
  (measurable_mask' d A).mono (iSup₂_le fun i _ => (measurable_pi_apply i).comap_le) le_rfl

lemma indep_mask (ρ : Measure D) [IsProbabilityMeasure ρ] (d : D) (A : Set ι) {U V : Set (ι → D)}
    (hU : MeasurableSet U) (hV : MeasurableSet V) :
    (Measure.infinitePi fun _ : ι => ρ).real (mask d Aᶜ ⁻¹' U ∩ mask d A ⁻¹' V) =
      (Measure.infinitePi fun _ : ι => ρ).real (mask d Aᶜ ⁻¹' U) *
      (Measure.infinitePi fun _ : ι => ρ).real (mask d A ⁻¹' V) := by
  have h1 := iIndepFun_infinitePi (P := fun _ : ι => ρ) (X := fun _ x => x) fun _ => measurable_id
  have h2 := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) h1
    (disjoint_compl_right (a := A))
  have h3 := measurable_mask' d Aᶜ hU
  rw [compl_compl] at h3
  have h := (Indep_iff _ _ _).1 h2 _ _ h3 (measurable_mask' d A hV)
  simp only [Measure.real, h, ENNReal.toReal_mul]

lemma decouple (ρ : Measure D) [IsProbabilityMeasure ρ] (d : D) (A : Set ι) {U V G : Set (ι → D)}
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (h1 : ∀ ω ∈ G, ω ∈ U ↔ mask d Aᶜ ω ∈ U) (h2 : ∀ ω ∈ G, ω ∈ V ↔ mask d A ω ∈ V) :
    |(Measure.infinitePi fun _ : ι => ρ).real (U ∩ V) - (Measure.infinitePi fun _ : ι => ρ).real U *
      (Measure.infinitePi fun _ : ι => ρ).real V| ≤ 4 * (Measure.infinitePi fun _ : ι => ρ).real Gᶜ := by
  set m := Measure.infinitePi fun _ : ι => ρ
  have hi := indep_mask ρ d A hU hV
  set U' := mask d Aᶜ ⁻¹' U
  set V' := mask d A ⁻¹' V
  have cmp : ∀ X Y : Set (ι → D), (∀ ω ∈ G, ω ∈ X ↔ ω ∈ Y) → |m.real X - m.real Y| ≤ m.real Gᶜ := by
    have one : ∀ X Y : Set (ι → D), (∀ ω ∈ G, ω ∈ X → ω ∈ Y) → m.real X ≤ m.real Y + m.real Gᶜ := by
      intro X Y h
      refine (measureReal_mono (s₂ := Y ∪ Gᶜ) (fun ω hω => ?_)).trans (measureReal_union_le _ _)
      by_cases hg : ω ∈ G
      · exact Or.inl (h ω hg hω)
      · exact Or.inr hg
    intro X Y h
    have a := one X Y fun ω hω => (h ω hω).1
    have b := one Y X fun ω hω => (h ω hω).2
    rw [abs_le]; constructor <;> linarith
  have a := cmp U U' h1
  have b := cmp V V' h2
  have c := cmp (U ∩ V) (U' ∩ V') fun ω hω => and_congr (h1 ω hω) (h2 ω hω)
  rw [hi] at c
  have u0 : 0 ≤ m.real U := measureReal_nonneg
  have u1 : m.real U ≤ 1 := measureReal_le_one
  have v0 : 0 ≤ m.real V' := measureReal_nonneg
  have v1 : m.real V' ≤ 1 := measureReal_le_one
  have g0 : 0 ≤ m.real Gᶜ := measureReal_nonneg
  have e : m.real (U ∩ V) - m.real U * m.real V = (m.real (U ∩ V) - m.real U' * m.real V')
      - (m.real U - m.real U') * m.real V' - m.real U * (m.real V - m.real V') := by ring
  rw [e]
  have x1 : |(m.real U - m.real U') * m.real V'| ≤ m.real Gᶜ := by
    rw [abs_mul, abs_of_nonneg v0]; nlinarith [abs_nonneg (m.real U - m.real U')]
  have x2 : |m.real U * (m.real V - m.real V')| ≤ m.real Gᶜ := by
    rw [abs_mul, abs_of_nonneg u0]; nlinarith [abs_nonneg (m.real V - m.real V')]
  rw [abs_le] at *
  constructor <;> linarith [c.1, c.2, x1.1, x1.2, x2.1, x2.2]

end PopaMixing
