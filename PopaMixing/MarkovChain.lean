module

public import Mathlib
public import PopaMixing.Tree

@[expose] public section

/-! Laws of tree-indexed Markov chains with finitely many states. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PopaMixing

variable {S S' E : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Finite S'] [MeasurableSpace S'] [MeasurableSingletonClass S']
  [MeasurableSpace E]

/-- Cylinder. -/
def cyl (T : Finset FF) (η : FF → S) : Set (FF → S) := {x | ∀ v ∈ T, x v = η v}

lemma measurableSet_cyl (T : Finset FF) (η : FF → S) : MeasurableSet (cyl T η) := by
  have : cyl T η = ⋂ v ∈ T, (fun x : FF → S => x v) ⁻¹' {η v} := by ext; simp [cyl]
  rw [this]
  exact Finset.measurableSet_biInter _ fun v _ => measurable_pi_apply v (measurableSet_singleton _)

/-- Two laws which agree on cylinders over all large balls coincide. -/
lemma law_ext {m m' : Measure (FF → S)} [IsProbabilityMeasure m] [IsProbabilityMeasure m']
    (r₀ : ℕ) (h : ∀ r ≥ r₀, ∀ η, m (cyl (ball r) η) = m' (cyl (ball r) η)) : m = m' := by
  classical
  have key : ∀ (I : Finset FF), m.map I.restrict = m'.map I.restrict := by
    intro I
    obtain ⟨r₁, hr₁⟩ := exists_ball I
    set r := max r₀ r₁
    have hr : I ⊆ ball r := hr₁.trans fun v hv => by
      rw [mem_ball] at *; exact hv.trans (le_max_right _ _)
    have hb : m.map (ball r).restrict = m'.map (ball r).restrict := by
      refine Measure.ext_of_singleton fun ξ => ?_
      rcases isEmpty_or_nonempty S with hS | ⟨⟨s0⟩⟩
      · exact (hS.false (ξ ⟨1, by simp⟩)).elim
      let η : FF → S := fun v => if hv : v ∈ ball r then ξ ⟨v, hv⟩ else s0
      have he : (ball r).restrict ⁻¹' ({ξ} : Set (ball r → S)) = cyl (ball r) η := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, cyl, Set.mem_setOf_eq, η]
        constructor
        · rintro rfl v hv; simp [hv]
        · intro hx; ext ⟨v, hv⟩; simpa [hv] using hx v hv
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _),
        Measure.map_apply (by fun_prop) (measurableSet_singleton _), he, h r (le_max_left _ _)]
    have hc : I.restrict (π := fun _ => S) = Finset.restrict₂ hr ∘ (ball r).restrict := rfl
    rw [hc, ← Measure.map_map (by fun_prop) (by fun_prop), hb,
      Measure.map_map (by fun_prop) (by fun_prop)]
  exact IsProjectiveLimit.unique (P := fun I => m'.map I.restrict) (fun I => key I) fun I => rfl

/-- Characterisation of the tree chain with initial law `p` and kernel `q`. -/
def IsChain (m : Measure (FF → S)) (p : Measure S) (q : S → Measure S) : Prop :=
  ∀ T, ParClosed T → ∀ η, m (cyl T η) = p {η 1} * ∏ v ∈ T.erase 1, q (η (par v)) {η v}

lemma IsChain.unique {m m' : Measure (FF → S)} [IsProbabilityMeasure m] [IsProbabilityMeasure m']
    {p q} (h : IsChain m p q) (h' : IsChain m' p q) : m = m' :=
  law_ext 0 fun r _ η => by rw [h _ (parClosed_ball r), h' _ (parClosed_ball r)]

/-- The chain driven by vertex data `e`. -/
noncomputable def run (a : E → S) (f : E → S → S) (e : FF → E) (v : FF) : S :=
  if h : v = 1 then a (e 1) else f (e v) (run a f e (par v))
termination_by v.norm
decreasing_by exact norm_par_lt h

lemma run_one (a : E → S) (f : E → S → S) (e) : run a f e 1 = a (e 1) := by rw [run]; simp
lemma run_ne (a : E → S) (f : E → S → S) (e) {v : FF} (h : v ≠ 1) :
    run a f e v = f (e v) (run a f e (par v)) := by rw [run]; simp [h]

@[elab_as_elim]
lemma tree_induction {P : FF → Prop} (h1 : P 1) (h : ∀ v, v ≠ 1 → P (par v) → P v) (v : FF) :
    P v := by
  induction hn : v.norm using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases hv : v = 1
    · rw [hv]; exact h1
    · exact h v hv (ih _ (hn ▸ norm_par_lt hv) _ rfl)

lemma measurable_run {a : E → S} {f : E → S → S} (ha : Measurable a) (hf : ∀ s, Measurable (f · s)) :
    Measurable (run a f) := by
  refine measurable_pi_iff.2 fun v => ?_
  induction v using tree_induction with
  | h1 => simp_rw [run_one]; exact ha.comp (measurable_pi_apply 1)
  | h v hv ih =>
    simp_rw [run_ne a f _ hv]
    have : Measurable fun p : E × S => f p.1 p.2 := measurable_from_prod_countable_left hf
    exact this.comp ((measurable_pi_apply v).prodMk ih)

lemma run_mem_cyl (a : E → S) (f : E → S → S) (e : FF → E) {T} (hT : ParClosed T) (η : FF → S) :
    run a f e ∈ cyl T η ↔ a (e 1) = η 1 ∧ ∀ v ∈ T.erase 1, f (e v) (η (par v)) = η v := by
  constructor
  · intro h
    refine ⟨by rw [← run_one a f e]; exact h 1 hT.1, fun v hv => ?_⟩
    rw [Finset.mem_erase] at hv
    rw [← h _ (hT.2 v hv.2), ← run_ne a f e hv.1]; exact h v hv.2
  · rintro ⟨h1, h2⟩ v
    induction v using tree_induction with
    | h1 => intro _; rw [run_one, h1]
    | h v hv ih =>
      intro hvT
      rw [run_ne a f e hv, ih (hT.2 v hvT)]
      exact h2 v (Finset.mem_erase.2 ⟨hv, hvT⟩)

lemma isChain_run (ε : Measure E) [IsProbabilityMeasure ε] {a : E → S} {f : E → S → S}
    (ha : Measurable a) (hf : ∀ s, Measurable (f · s)) :
    IsChain ((Measure.infinitePi fun _ : FF => ε).map (run a f)) (ε.map a)
      (fun s => ε.map (f · s)) := by
  classical
  intro T hT η
  rw [Measure.map_apply (measurable_run ha hf) (measurableSet_cyl T η)]
  let t : FF → Set E := fun v => if v = 1 then a ⁻¹' {η 1} else (f · (η (par v))) ⁻¹' {η v}
  have ht : ∀ v, MeasurableSet (t v) := by
    intro v; dsimp only [t]; split_ifs
    · exact ha (measurableSet_singleton _)
    · exact hf _ (measurableSet_singleton _)
  have : run a f ⁻¹' cyl T η = Set.pi T t := by
    ext e
    rw [Set.mem_preimage, run_mem_cyl a f e hT, Set.mem_pi]
    constructor
    · rintro ⟨h1, h2⟩ v hv
      by_cases h : v = 1
      · subst h; simpa [t] using h1
      · simpa [t, h] using h2 v (Finset.mem_erase.2 ⟨h, hv⟩)
    · intro h
      refine ⟨by simpa [t] using h 1 hT.1, fun v hv => ?_⟩
      rw [Finset.mem_erase] at hv
      simpa [t, hv.1] using h v hv.2
  rw [this, Measure.infinitePi_pi _ fun v _ => ht v, ← Finset.mul_prod_erase T _ hT.1]
  congr 1
  · simp only [t, if_true]; rw [Measure.map_apply ha (measurableSet_singleton _)]
  · refine Finset.prod_congr rfl fun v hv => ?_
    simp only [t, if_neg (Finset.mem_erase.1 hv).1]
    rw [Measure.map_apply (hf _) (measurableSet_singleton _)]

/-! ### Shift invariance -/

def shift (g : FF) (x : FF → S) : FF → S := fun v => x (g⁻¹ * v)

lemma measurable_shift (g : FF) : Measurable (shift (S := S) g) :=
  measurable_pi_iff.2 fun v => measurable_pi_apply _

lemma IsChain.shift_letter {m : Measure (FF → S)} [IsProbabilityMeasure m] {p : Measure S}
    {q : S → Measure S} (h : IsChain m p q) (hrev : ∀ s s', p {s} * q s {s'} = p {s'} * q s' {s})
    (l : Fin 2 × Bool) : m.map (shift (letter l)) = m := by
  classical
  have : IsProbabilityMeasure (m.map (shift (S := S) (letter l))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_shift _).aemeasurable).2 inferInstance
  refine law_ext 1 fun r hr η => ?_
  set s := letter l with hs
  have hT := parClosed_ball r
  set T := ball r
  have hsT : s ∈ T := by simp [T, FreeGroup.norm, hs, letter_toWord, hr]
  have hs1 : s ≠ 1 := letter_ne_one l
  let T' : Finset FF := T.image (s⁻¹ * ·)
  have memT' : ∀ v, v ∈ T' ↔ s * v ∈ T := by
    intro v; simp only [T', Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩; simpa using hu
    · intro h; exact ⟨_, h, by simp⟩
  have key : ∀ v, v ≠ 1 → s * v ≠ 1 → par (s * v) = s * par v := fun v => par_letter_mul l v
  have hT' : ParClosed T' := by
    refine ⟨(memT' 1).2 (by simpa using hsT), fun v hv => (memT' _).2 ?_⟩
    rw [memT'] at hv
    by_cases h1 : v = 1
    · subst h1; simpa using hsT
    by_cases h2 : s * v = 1
    · have : v = letter (l.1, !l.2) := by rw [← letter_inv, ← hs]; exact eq_inv_of_mul_eq_one_right h2
      rw [this, par_letter]; simpa using hsT
    · rw [← key v h1 h2]; exact hT.2 _ hv
  rw [Measure.map_apply (measurable_shift _) (measurableSet_cyl _ _)]
  have he : shift s ⁻¹' cyl T η = cyl T' (fun v => η (s * v)) := by
    ext x
    simp only [Set.mem_preimage, cyl, Set.mem_setOf_eq, shift]
    constructor
    · intro hx v hv; simpa using hx (s * v) ((memT' v).1 hv)
    · intro hx v hv; simpa using hx (s⁻¹ * v) ((memT' _).2 (by simpa using hv))
  rw [he, h _ hT', h _ hT]
  have e1 : ∏ v ∈ T'.erase 1, q (η (s * par v)) {η (s * v)}
      = ∏ u ∈ T.erase s, q (η (s * par (s⁻¹ * u))) {η u} := by
    refine Finset.prod_nbij' (s * ·) (s⁻¹ * ·) ?_ ?_ ?_ ?_ ?_
    · intro v hv; rw [Finset.mem_erase, memT'] at hv
      exact Finset.mem_erase.2 ⟨by simpa using hv.1, hv.2⟩
    · intro v hv; rw [Finset.mem_erase] at hv
      refine Finset.mem_erase.2 ⟨fun h0 => hv.1 (inv_mul_eq_one.1 h0).symm, (memT' _).2 (by simpa using hv.2)⟩
    · intro v _; simp
    · intro v _; simp
    · intro v _; simp
  rw [e1]
  have h1s : (1 : FF) ∈ T.erase s := Finset.mem_erase.2 ⟨hs1.symm, hT.1⟩
  have hs1' : s ∈ T.erase 1 := Finset.mem_erase.2 ⟨hs1, hsT⟩
  rw [← Finset.mul_prod_erase _ _ h1s, ← Finset.mul_prod_erase _ _ hs1', ← mul_assoc, ← mul_assoc]
  congr 1
  · have : par (s⁻¹ * 1) = 1 := by rw [mul_one, hs, letter_inv, par_letter]
    rw [this, hs, par_letter, ← hs]; simpa using hrev _ _
  · rw [Finset.erase_right_comm]
    refine Finset.prod_congr rfl fun u hu => ?_
    simp only [Finset.mem_erase] at hu
    have := key (s⁻¹ * u) (fun h0 => hu.1 (inv_mul_eq_one.1 h0).symm) (by simpa using hu.2.1)
    rw [← this]; simp

lemma IsChain.shift_inv {m : Measure (FF → S)} [IsProbabilityMeasure m] {p : Measure S}
    {q : S → Measure S} (h : IsChain m p q) (hrev : ∀ s s', p {s} * q s {s'} = p {s'} * q s' {s})
    (g : FF) : m.map (shift g) = m := by
  induction g using right_induction with
  | h1 => convert Measure.map_id; ext x v; simp [shift]
  | h v l _ ih =>
    have : shift (S := S) (v * letter l) = shift v ∘ shift (letter l) := by
      ext x w; simp [shift, mul_assoc]
    rw [this, ← Measure.map_map (measurable_shift _) (measurable_shift _), h.shift_letter hrev, ih]

end PopaMixing
