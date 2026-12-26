module

public import Mathlib
public import PopaMixing.BaseAlgebra
public import PopaMixing.Conjugation

@[expose] public section

/-! The unitaries attached to a central involutive cocycle. -/
open MeasureTheory Set Filter Topology ComplexConjugate
open scoped ENNReal
namespace PopaMixing

section piece
variable {Y ι : Type*} [MeasurableSpace Y] {m : Measure Y} [Countable ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

lemma mp_piecewise {c : Y → ι} (hc : Measurable c) {ψ : ι → Y → Y} (hψ : ∀ i, MeasurePreserving (ψ i) m m)
    (h : ∀ i y, c (ψ i y) = i ↔ c y = i) (hm : Measurable fun y => ψ (c y) y) :
    MeasurePreserving (fun y => ψ (c y) y) m m := by
  refine ⟨hm, Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply hm hE]
  have hd : ∀ i, MeasurableSet (c ⁻¹' {i}) := fun i => hc (.of_discrete)
  have key : ∀ F : Set Y, MeasurableSet F → m F = ∑' i, m (c ⁻¹' {i} ∩ F) := by
    intro F hF
    rw [← measure_iUnion (fun i j hij => ?_) (fun i => (hd i).inter hF)]
    · congr 1; ext y; simp
    · refine Set.disjoint_left.2 fun y h1 h2 => hij ?_
      exact (h1.1 : c y = i).symm.trans h2.1
  rw [key _ (hm hE), key _ hE]
  refine tsum_congr fun i => ?_
  rw [← (hψ i).measure_preimage ((hd i).inter hE).nullMeasurableSet]
  congr 1; ext y
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩; rw [h1] at h2; exact ⟨(h i y).2 h1, h2⟩
  · rintro ⟨h1, h2⟩; have h1 := (h i y).1 h1; exact ⟨h1, by rw [h1]; exact h2⟩

lemma norm_le_supp {F : HH m} {E : Set Y} (hE : MeasurableSet E) (hfin : m E ≠ ⊤) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ y ∂m, ‖F y‖ ≤ E.indicator (fun _ => C) y) : ‖F‖ ≤ C * √(m.real E) := by
  have h1 : ‖F‖ ≤ ‖indicatorConstLp (E := ℝ) 2 hE hfin C‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h, indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := hfin) (c := C)] with y h1 h2
    rw [h2]; exact h1.trans (le_abs_self _)
  refine h1.trans (le_of_eq ?_)
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), Real.norm_of_nonneg hC, Real.sqrt_eq_rpow]
  norm_num

lemma ind_iff {Z W : Type*} {U : Set Z} {V : Set W} {z w} (h : z ∈ U ↔ w ∈ V) :
    U.indicator (fun _ => (1 : ℂ)) z = V.indicator (fun _ => (1 : ℂ)) w := by
  by_cases hz : z ∈ U
  · rw [indicator_of_mem hz, indicator_of_mem (h.1 hz)]
  · rw [indicator_of_notMem hz, indicator_of_notMem fun hw => hz (h.2 hw)]
lemma ind_diff {Z W : Type*} (U : Set Z) (V : Set W) (z w) :
    ‖U.indicator (fun _ => (1 : ℂ)) z - V.indicator (fun _ => (1 : ℂ)) w‖ ≤ 1 := by
  by_cases hz : z ∈ U <;> by_cases hw : w ∈ V <;> simp [hz, hw]
lemma ind_le {Z : Type*} (U : Set Z) (z) : ‖U.indicator (fun _ => (1 : ℂ)) z‖ ≤ 1 := by
  by_cases hz : z ∈ U <;> simp [hz]
end piece

variable {Γ X : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
  [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]

/-- Central involutive cocycles `t n`, asymptotically invariant signs `b n`, and a generating system of sets. -/
structure Cocy (Γ X : Type*) [Group Γ] [MeasurableSpace Γ] [MeasurableSpace X] [MulAction Γ X] (μ : Measure X) where
  t : ℕ → X → Γ
  t_meas : ∀ n, Measurable (t n)
  t_fin : ∀ n, (range (t n)).Finite
  t_comm : ∀ n x γ, t n x * γ = γ * t n x
  t_sq : ∀ n x, t n x * t n x = 1
  t_inv : ∀ n m x, t n (t m x • x) = t n x
  b : ℕ → X → Bool
  b_meas : ∀ n, Measurable (b n)
  b_flip : ∀ n x, b n (t n x • x) = !b n x
  b_ne : ∀ n m x, m ≠ n → b n (t m x • x) = b n x
  t_sum : ∀ γ : Γ, Summable fun n => √(μ.real {x | t n (γ • x) ≠ t n x})
  b_lim : ∀ γ : Γ, Tendsto (fun n => μ.real {x | b n (γ • x) ≠ b n x}) atTop (𝓝 0)
  B : Set (Set X)
  B_pi : IsPiSystem B
  B_gen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom B
  B_univ : univ ∈ B
  B_m : ∀ E ∈ B, MeasurableSet E
  B_sum : ∀ E ∈ B, Summable fun n => √(μ.real {x | ¬(t n x • x ∈ E ↔ x ∈ E)})

namespace Cocy
variable (c : Cocy Γ X μ)

omit [Countable Γ] [DiscreteMeasurableSpace Γ] [IsProbabilityMeasure μ] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma t_iinv (n x) : (c.t n x)⁻¹ = c.t n x := inv_eq_of_mul_eq_one_left (c.t_sq n x)
omit [Countable Γ] [DiscreteMeasurableSpace Γ] [IsProbabilityMeasure μ] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma t_iff (n i) (x : X) : c.t n (i • x) = i ↔ c.t n x = i := by
  constructor
  · intro h
    have h1 := c.t_inv n n (i • x)
    have h2 := c.t_sq n (i • x)
    rw [h] at h1 h2
    rwa [smul_smul, h2, one_smul] at h1
  · rintro rfl; exact c.t_inv n n x
omit [Countable Γ] [DiscreteMeasurableSpace Γ] [IsProbabilityMeasure μ] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma t_iff' (n i) (x : X) : c.t n (i⁻¹ • x) = i ↔ c.t n x = i := by
  constructor
  · intro h
    have : i⁻¹ = i := by conv_lhs => rw [← h, c.t_iinv, h]
    rw [this] at h; exact (c.t_iff n i x).1 h
  · intro h
    have : i⁻¹ = i := by conv_lhs => rw [← h, c.t_iinv, h]
    rw [this]; exact (c.t_iff n i x).2 h

/-- The two transformations. -/
def φ (n : ℕ) (p : X × Γ) : X × Γ := (c.t n p.1 • p.1, c.t n p.1 * p.2)
def φ' (n : ℕ) (p : X × Γ) : X × Γ := (p.1, p.2 * c.t n (p.2⁻¹ • p.1))

omit [IsProbabilityMeasure μ] [SMulInvariantMeasure Γ X μ] in
lemma meas_sm {f : X × Γ → Γ} (hf : Measurable f) : Measurable fun p : X × Γ => f p • p.1 := by
  have h : Measurable fun q : X × Γ => q.2 • q.1 := measurable_from_prod_countable_left fun y => measurable_const_smul y
  exact h.comp (measurable_fst.prodMk hf)

lemma mp_φ (n) : MeasurePreserving (c.φ n) (mm Γ μ) (mm Γ μ) := by
  have hc : Measurable fun p : X × Γ => c.t n p.1 := (c.t_meas n).comp measurable_fst
  have h1 : ∀ i : Γ, MeasurePreserving (fun p : X × Γ => (i • p.1, i * p.2)) (mm Γ μ) (mm Γ μ) := fun i => by
    have := mp_u (Γ := Γ) μ i⁻¹; simpa using this
  refine mp_piecewise (ψ := fun i p => (i • p.1, i * p.2)) hc h1 (fun i p => c.t_iff n i p.1) ?_
  exact (meas_sm hc).prodMk (Measurable.of_discrete.comp (hc.prodMk measurable_snd) (g := fun q : Γ × Γ => q.1 * q.2))

lemma mp_φ' (n) : MeasurePreserving (c.φ' n) (mm Γ μ) (mm Γ μ) := by
  have hc : Measurable fun p : X × Γ => c.t n (p.2⁻¹ • p.1) :=
    (c.t_meas n).comp (meas_sm (Measurable.of_discrete.comp measurable_snd))
  refine mp_piecewise (ψ := fun i p => (p.1, p.2 * i)) hc (fun i => mp_r μ i) (fun i p => ?_) ?_
  · change c.t n ((p.2 * i)⁻¹ • p.1) = i ↔ _
    rw [mul_inv_rev, mul_smul]; exact c.t_iff' n i _
  · exact measurable_fst.prodMk (Measurable.of_discrete.comp (measurable_snd.prodMk hc) (g := fun q : Γ × Γ => q.1 * q.2))

noncomputable def v (n : ℕ) : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ) := cmp _ (c.mp_φ n)
noncomputable def v' (n : ℕ) : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ) := cmp _ (c.mp_φ' n)

omit [Countable Γ] [DiscreteMeasurableSpace Γ] [IsProbabilityMeasure μ] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma φ_comm (n m) : c.φ n ∘ c.φ m = c.φ m ∘ c.φ n := by
  ext1 ⟨x, σ⟩
  simp only [Function.comp, φ, c.t_inv, smul_smul, ← mul_assoc, c.t_comm n x]
omit [Countable Γ] [DiscreteMeasurableSpace Γ] [IsProbabilityMeasure μ] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma φ_sq (n) : c.φ n ∘ c.φ n = id := by
  ext1 ⟨x, σ⟩
  simp only [Function.comp, φ, c.t_inv, smul_smul, ← mul_assoc, c.t_sq, one_smul, one_mul, id]
omit [Countable Γ] [DiscreteMeasurableSpace Γ] [IsProbabilityMeasure μ] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma φ'_two (n m x σ) : c.φ' n (c.φ' m (x, σ)) = (x, σ * (c.t m (σ⁻¹ • x) * c.t n (σ⁻¹ • x))) := by
  simp only [φ', mul_inv_rev, mul_smul, c.t_iinv, c.t_inv, mul_assoc]
omit [Countable Γ] [DiscreteMeasurableSpace Γ] [IsProbabilityMeasure μ] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma φ'_comm (n m) : c.φ' n ∘ c.φ' m = c.φ' m ∘ c.φ' n := by
  ext1 ⟨x, σ⟩
  simp only [Function.comp, φ'_two, c.t_comm n]
omit [Countable Γ] [DiscreteMeasurableSpace Γ] [IsProbabilityMeasure μ] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma φ'_sq (n) : c.φ' n ∘ c.φ' n = id := by
  ext1 ⟨x, σ⟩
  simp only [Function.comp, φ'_two, c.t_sq, mul_one, id]

/-- Signs. -/
noncomputable def sg (b : Bool) : ℂ := if b then 1 else -1
lemma sg_not (b) : sg (!b) = - sg b := by cases b <;> simp [sg]
lemma sg_sq (b) : sg b * sg b = 1 := by cases b <;> simp [sg]
lemma sg_norm (b) : ‖sg b‖ = 1 := by cases b <;> simp [sg]
lemma sg_conj (b) : conj (sg b) = sg b := by cases b <;> simp [sg]
lemma sg_sub (b b') : ‖sg b - sg b'‖ ≤ if b = b' then 0 else 2 := by
  cases b <;> cases b' <;> simp [sg] <;> norm_num
omit [Countable Γ] [DiscreteMeasurableSpace Γ] [IsProbabilityMeasure μ] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma bdd_b (n) : Bdd fun x => sg (c.b n x) :=
  ⟨(Measurable.of_discrete (f := sg)).comp (c.b_meas n), 1, fun x => (sg_norm _).le⟩

noncomputable def d (n : ℕ) : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ) := lOp Γ μ fun x => sg (c.b n x)
noncomputable def d' (n : ℕ) : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ) := sOp Γ μ fun x => sg (c.b n x)

section sums
variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y}
lemma bdd_sum (s : Finset Γ) (E : Γ → Y → ℂ) (hE : ∀ i, Bdd (E i)) : Bdd fun y => ∑ i ∈ s, E i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bdd.const (Y := Y) 0
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hE i).add ih
lemma mulOp_sum (s : Finset Γ) (E : Γ → Y → ℂ) (hE : ∀ i, Bdd (E i)) :
    ∑ i ∈ s, mulOp m (E i) = mulOp m fun y => ∑ i ∈ s, E i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [mulOp_const]; exact (zero_smul ℂ _).symm
  | insert i s hi ih => simp only [Finset.sum_insert hi]; rw [ih, mulOp_add (hE i) (bdd_sum s E hE)]
lemma sum_dec (s : Finset Γ) (E : Γ → Y → ℂ) (hE : ∀ i, Bdd (E i)) (h1 : ∀ y, ∑ i ∈ s, E i y = 1)
    (A : HH m →L[ℂ] HH m) (D : Γ → HH m →L[ℂ] HH m) (h : ∀ i, mulOp m (E i) * A = mulOp m (E i) * D i) :
    A = ∑ i ∈ s, mulOp m (E i) * D i := by
  rw [← Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_mul, mulOp_sum s E hE]
  simp only [h1]
  rw [mulOp_const, one_smul, one_mul]
end sums

omit [Countable Γ] [IsProbabilityMeasure μ] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma bdd_e (n i) : Bdd ((c.t n ⁻¹' {i}).indicator fun _ => (1 : ℂ)) := .ind (c.t_meas n .of_discrete)

omit [Countable Γ] [DiscreteMeasurableSpace Γ] [IsProbabilityMeasure μ] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma sum_e (n) (x : X) : ∑ i ∈ (c.t_fin n).toFinset, (c.t n ⁻¹' {i}).indicator (fun _ => (1 : ℂ)) x = 1 := by
  classical
  simp only [indicator_apply, mem_preimage, mem_singleton_iff]
  rw [Finset.sum_ite_eq]; simp

lemma v_mem (n) : c.v n ∈ crossed Γ μ := by
  have h := sum_dec (m := mm Γ μ) (c.t_fin n).toFinset
    (fun i p => (c.t n ⁻¹' {i}).indicator (fun _ => (1 : ℂ)) p.1) (fun i => bdd_l (c.bdd_e n i))
    (fun p => c.sum_e n p.1) (c.v n) (fun i => uOp μ i⁻¹) (fun i => by
      ext1 F; refine Lp.ext ?_
      filter_upwards [coe_mulOp (m := mm Γ μ) (bdd_l (c.bdd_e n i)) (c.v n F),
        coe_mulOp (m := mm Γ μ) (bdd_l (c.bdd_e n i)) (uOp μ i⁻¹ F), coe_cmp (c.mp_φ n) F, coe_cmp (mp_u μ i⁻¹) F]
        with p h1 h2 h3 h4
      rw [mulA, mulA, h1, h2, v, h3, uOp, h4]
      by_cases hp : c.t n p.1 = i
      · simp [φ, hp]
      · simp [indicator, hp])
  rw [h]
  exact sum_mem fun i _ => mul_mem (l_mem (c.bdd_e n i)) (u_mem _)

lemma v'_c (n) : InC (c.v' n) := by
  have h := sum_dec (m := mm Γ μ) (c.t_fin n).toFinset
    (fun i p => (c.t n ⁻¹' {i}).indicator (fun _ => (1 : ℂ)) (p.2⁻¹ • p.1)) (fun i => bdd_s (c.bdd_e n i))
    (fun p => c.sum_e n (p.2⁻¹ • p.1)) (c.v' n) (fun i => rOp μ i) (fun i => by
      ext1 F; refine Lp.ext ?_
      filter_upwards [coe_mulOp (m := mm Γ μ) (bdd_s (c.bdd_e n i)) (c.v' n F),
        coe_mulOp (m := mm Γ μ) (bdd_s (c.bdd_e n i)) (rOp μ i F), coe_cmp (c.mp_φ' n) F, coe_cmp (mp_r μ i) F]
        with p h1 h2 h3 h4
      rw [mulA, mulA, h1, h2, v', h3, rOp, h4]
      by_cases hp : c.t n (p.2⁻¹ • p.1) = i
      · simp [φ', hp]
      · simp [indicator, hp])
  rw [h]
  refine Finset.sum_induction _ InC (fun _ _ h1 h2 => h1.add h2) ?_ fun i _ => (inC_s (c.bdd_e n i)).mul (inC_r i)
  exact fun s _ => ⟨by rw [mul_zero, zero_mul], by rw [mul_zero, zero_mul]⟩

omit [SMulInvariantMeasure Γ X μ] [MeasurableConstSMul Γ X] [MulAction Γ X] in
lemma ae_xi : ∀ᵐ p ∂mm Γ μ, xi Γ μ p = (univ ×ˢ {(1 : Γ)}).indicator (fun _ => (1 : ℂ)) p := by
  refine (ae_mm (μ := μ) (P := fun p : X × Γ => xi Γ μ p = (univ ×ˢ {(1 : Γ)}).indicator (fun _ => (1 : ℂ)) p)).2 fun σ => ?_
  filter_upwards [coe_xi (μ := μ) σ] with x hx
  rw [hx]
  by_cases h : σ = 1
  · subst h; simp
  · simp [h]

lemma v_xi (n) : c.v n (xi Γ μ) = c.v' n (xi Γ μ) := by
  refine Lp.ext ?_
  filter_upwards [coe_cmp (c.mp_φ n) (xi Γ μ), coe_cmp (c.mp_φ' n) (xi Γ μ),
    (c.mp_φ n).quasiMeasurePreserving.ae ae_xi, (c.mp_φ' n).quasiMeasurePreserving.ae ae_xi] with p h1 h2 h3 h4
  rw [v, v', h1, h2, h3, h4]
  have : (c.t n p.1 * p.2 = 1) ↔ p.2 * c.t n (p.2⁻¹ • p.1) = 1 := by
    constructor
    · intro h
      have h2 : p.2 = c.t n p.1 := by rw [← c.t_iinv]; exact eq_inv_of_mul_eq_one_right h
      rw [h2, c.t_iinv, c.t_inv, c.t_sq]
    · intro h
      have h2 : c.t n (p.2⁻¹ • p.1) = p.2 := by rw [← c.t_iinv]; exact (eq_inv_of_mul_eq_one_left h).symm
      have h3 := (c.t_iff' n _ _).1 h2
      have h4 := c.t_sq n p.1
      nth_rw 2 [h3] at h4; exact h4
  exact ind_iff (by simp [φ, φ', this])

lemma d_xi (n) : c.d n (xi Γ μ) = c.d' n (xi Γ μ) := by
  refine Lp.ext ?_
  filter_upwards [coe_mulOp (m := mm Γ μ) (bdd_l (c.bdd_b n)) (xi Γ μ), coe_mulOp (m := mm Γ μ) (bdd_s (c.bdd_b n)) (xi Γ μ),
    ae_xi (Γ := Γ) (μ := μ)] with p h1 h2 h3
  rw [d, d', lOp, sOp, h1, h2, h3]
  by_cases h : p.2 = 1
  · simp [h]
  · simp [indicator, h]

/-- The graph sets used to bound the norms. -/
lemma graph_meas {S : Set X} (hS : MeasurableSet S) {g : X → Γ} (hg : Measurable g) :
    MeasurableSet {p : X × Γ | p.1 ∈ S ∧ p.2 = g p.1} ∧ mm Γ μ {p : X × Γ | p.1 ∈ S ∧ p.2 = g p.1} = μ S := by
  have h1 : MeasurableSet {p : X × Γ | p.1 ∈ S ∧ p.2 = g p.1} := by
    have e : {p : X × Γ | p.1 ∈ S ∧ p.2 = g p.1} = Prod.fst ⁻¹' S ∩ (fun p : X × Γ => (p.2, g p.1)) ⁻¹' {q : Γ × Γ | q.1 = q.2} := rfl
    rw [e]
    exact (measurable_fst hS).inter ((measurable_snd.prodMk (hg.comp measurable_fst)) .of_discrete)
  refine ⟨h1, ?_⟩
  rw [mm, Measure.prod_apply h1]
  have : ∀ x, Measure.count (Prod.mk x ⁻¹' {p : X × Γ | p.1 ∈ S ∧ p.2 = g p.1}) = S.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ S
    · have : (Prod.mk x ⁻¹' {p : X × Γ | p.1 ∈ S ∧ p.2 = g p.1}) = {g x} := by ext σ; simp [hx]
      rw [this, Measure.count_singleton]; simp [hx]
    · have : (Prod.mk x ⁻¹' {p : X × Γ | p.1 ∈ S ∧ p.2 = g p.1}) = ∅ := by ext σ; simp [hx]
      rw [this]; simp [hx]
  simp only [this]
  rw [lintegral_indicator hS]; simp

omit [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] [MulAction Γ X] in
lemma ae_ind {B : Set X} (hB : MeasurableSet B) (γ : Γ) :
    ∀ᵐ p ∂mm Γ μ, (ind hB γ : HH (mm Γ μ)) p = (B ×ˢ {γ}).indicator (fun _ => (1 : ℂ)) p := indicatorConstLp_coeFn

omit [IsProbabilityMeasure μ] [SMulInvariantMeasure Γ X μ] in
lemma meas_T (n) : Measurable fun x => c.t n x • x := by
  have := (meas_sm (X := X) (f := fun p : X × Γ => c.t n p.1) ((c.t_meas n).comp measurable_fst)).comp
    (measurable_id.prodMk (measurable_const (a := (1 : Γ))))
  exact this

lemma v_bound (n) {B : Set X} (hB : MeasurableSet B) (γ : Γ) :
    ‖c.v n (ind hB γ) - c.v' n (ind hB γ)‖ ≤ 2 * (√(μ.real {x | ¬(c.t n x • x ∈ B ↔ x ∈ B)}) + √(μ.real {x | c.t n (γ⁻¹ • x) ≠ c.t n x})) := by
  set S1 := {x | ¬(c.t n x • x ∈ B ↔ x ∈ B)}
  set S2 := {x | c.t n (γ⁻¹ • x) ≠ c.t n x}
  have m1 : MeasurableSet S1 := by
    have e : S1 = ((fun x => c.t n x • x) ⁻¹' B \ B) ∪ (B \ (fun x => c.t n x • x) ⁻¹' B) := by
      ext x; simp only [S1, mem_ofPred_eq, mem_union, mem_diff, mem_preimage]; tauto
    rw [e]; exact ((c.meas_T n hB).diff hB).union (hB.diff (c.meas_T n hB))
  have hg : Measurable fun x => c.t n (γ⁻¹ • x) := (c.t_meas n).comp (measurable_const_smul γ⁻¹)
  have m2 : MeasurableSet S2 :=
    (hg.prodMk (c.t_meas n)) (MeasurableSet.of_discrete (s := {q : Γ × Γ | q.1 ≠ q.2}))
  have hg1 : Measurable fun x => c.t n x * γ := (Measurable.of_discrete (f := fun σ => σ * γ)).comp (c.t_meas n)
  have hg2 : Measurable fun x => γ * c.t n (γ⁻¹ • x) := (Measurable.of_discrete (f := fun σ => γ * σ)).comp hg
  obtain ⟨a1, b1⟩ := graph_meas (μ := μ) (m1.union m2) hg1
  obtain ⟨a2, b2⟩ := graph_meas (μ := μ) (m1.union m2) hg2
  set E1 := {p : X × Γ | p.1 ∈ S1 ∪ S2 ∧ p.2 = c.t n p.1 * γ}
  set E2 := {p : X × Γ | p.1 ∈ S1 ∪ S2 ∧ p.2 = γ * c.t n (γ⁻¹ • p.1)}
  have hle : mm Γ μ (E1 ∪ E2) ≤ 2 * (μ S1 + μ S2) := by
    refine (measure_union_le _ _).trans ?_
    rw [b1, b2, two_mul]; exact add_le_add (measure_union_le _ _) (measure_union_le _ _)
  have hfin : 2 * (μ S1 + μ S2) ≠ ⊤ := by finiteness
  have key := norm_le_supp (F := c.v n (ind hB γ) - c.v' n (ind hB γ)) (a1.union a2) (ne_top_of_le_ne_top hfin hle) zero_le_one ?_
  · refine key.trans ?_
    rw [one_mul]
    have h1 : (mm Γ μ).real (E1 ∪ E2) ≤ 2 * (μ.real S1 + μ.real S2) := by
      have := ENNReal.toReal_mono hfin hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)] at this
    refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans ?_⟩
    have q1 := Real.sq_sqrt (measureReal_nonneg (μ := μ) (s := S1))
    have q2 := Real.sq_sqrt (measureReal_nonneg (μ := μ) (s := S2))
    nlinarith [Real.sqrt_nonneg (μ.real S1), Real.sqrt_nonneg (μ.real S2),
      mul_nonneg (Real.sqrt_nonneg (μ.real S1)) (Real.sqrt_nonneg (μ.real S2))]
  · filter_upwards [Lp.coeFn_sub (c.v n (ind hB γ)) (c.v' n (ind hB γ)), coe_cmp (c.mp_φ n) (ind hB γ),
      coe_cmp (c.mp_φ' n) (ind hB γ), (c.mp_φ n).quasiMeasurePreserving.ae (ae_ind hB γ),
      (c.mp_φ' n).quasiMeasurePreserving.ae (ae_ind hB γ)] with p h1 h2 h3 h4 h5
    classical
    rw [h1, Pi.sub_apply, v, v', h2, h3, h4, h5]
    have i1 : c.t n p.1 * p.2 = γ ↔ p.2 = c.t n p.1 * γ := by
      constructor
      · rintro rfl; rw [← mul_assoc, c.t_sq, one_mul]
      · intro h; rw [h, ← mul_assoc, c.t_sq, one_mul]
    have i2 : p.2 * c.t n (p.2⁻¹ • p.1) = γ ↔ p.2 = γ * c.t n (γ⁻¹ • p.1) := by
      constructor
      · intro h
        have : c.t n (γ⁻¹ • p.1) = c.t n (p.2⁻¹ • p.1) := by
          rw [← h, mul_inv_rev, mul_smul, c.t_iinv, c.t_inv]
        rw [this, ← h, mul_assoc, c.t_sq, mul_one]
      · intro h
        have : c.t n (p.2⁻¹ • p.1) = c.t n (γ⁻¹ • p.1) := by
          rw [h, mul_inv_rev, mul_smul, c.t_iinv, c.t_inv]
        rw [this]; nth_rw 1 [h]; rw [mul_assoc, c.t_sq, mul_one]
    have j1 : c.φ n p ∈ B ×ˢ {γ} ↔ c.t n p.1 • p.1 ∈ B ∧ p.2 = c.t n p.1 * γ := by
      simp only [φ, mem_prod, mem_singleton_iff, i1]
    have j2 : c.φ' n p ∈ B ×ˢ {γ} ↔ p.1 ∈ B ∧ p.2 = γ * c.t n (γ⁻¹ • p.1) := by
      simp only [φ', mem_prod, mem_singleton_iff, i2]
    by_cases hE : p ∈ E1 ∪ E2
    · rw [indicator_of_mem hE]; exact ind_diff _ _ _ _
    · rw [indicator_of_notMem hE, ind_iff (j1.trans (Iff.trans ?_ j2.symm)), sub_self, norm_zero]
      by_cases hS : p.1 ∈ S1 ∪ S2
      · have k1 : ¬ p.2 = c.t n p.1 * γ := fun h => hE (Or.inl ⟨hS, h⟩)
        have k2 : ¬ p.2 = γ * c.t n (γ⁻¹ • p.1) := fun h => hE (Or.inr ⟨hS, h⟩)
        simp only [k1, k2, and_false]
      · simp only [S1, S2, mem_union, mem_ofPred_eq, not_or, not_not] at hS
        rw [hS.2, ← c.t_comm n p.1 γ, hS.1]

lemma d_bound (n) {B : Set X} (hB : MeasurableSet B) (γ : Γ) :
    ‖c.d n (ind hB γ) - c.d' n (ind hB γ)‖ ≤ 2 * √(μ.real {x | c.b n (γ⁻¹ • x) ≠ c.b n x}) := by
  set S2 := {x | c.b n (γ⁻¹ • x) ≠ c.b n x}
  have m2 : MeasurableSet S2 :=
    (((c.b_meas n).comp (measurable_const_smul γ⁻¹)).prodMk (c.b_meas n)) (MeasurableSet.of_discrete (s := {q : Bool × Bool | q.1 ≠ q.2}))
  obtain ⟨a1, b1⟩ := graph_meas (μ := μ) m2 (measurable_const (a := γ))
  have := norm_le_supp (F := c.d n (ind hB γ) - c.d' n (ind hB γ)) a1 (by rw [b1]; finiteness) zero_le_two ?_
  · rwa [measureReal_def, b1] at this
  · filter_upwards [Lp.coeFn_sub (c.d n (ind hB γ)) (c.d' n (ind hB γ)), coe_mulOp (m := mm Γ μ) (bdd_l (c.bdd_b n)) (ind hB γ),
      coe_mulOp (m := mm Γ μ) (bdd_s (c.bdd_b n)) (ind hB γ), ae_ind (μ := μ) hB γ] with p h1 h2 h3 h4
    classical
    rw [h1, Pi.sub_apply, d, d', lOp, sOp, h2, h3, h4, ← sub_mul, norm_mul]
    set E := {p : X × Γ | p.1 ∈ S2 ∧ p.2 = γ}
    have h0 := sg_sub (c.b n p.1) (c.b n (p.2⁻¹ • p.1))
    by_cases hE : p ∈ E
    · rw [indicator_of_mem hE]
      refine (mul_le_mul (h0.trans (by split_ifs <;> norm_num)) (ind_le _ _) (norm_nonneg _) zero_le_two).trans (by norm_num)
    · rw [indicator_of_notMem hE]
      by_cases hp : p.2 = γ
      · have : c.b n (p.2⁻¹ • p.1) = c.b n p.1 := by
          by_contra hne; rw [hp] at hne; exact hE ⟨hne, hp⟩
        rw [this, sub_self, norm_zero, zero_mul]
      · rw [indicator_of_notMem (fun h : p ∈ B ×ˢ {γ} => hp h.2), norm_zero, mul_zero]

omit [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] [IsProbabilityMeasure μ] [Countable Γ] [Group Γ] [DiscreteMeasurableSpace Γ] in
lemma diag_comm {a b : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ)} (ha : a ∈ diag Γ μ) (hb : b ∈ diag Γ μ) : a * b = b * a := by
  have h1 : ∀ f, Bdd f → Comm (aSet Γ μ) (lOp Γ μ f) := by
    rintro f hf _ ⟨g, hg, rfl⟩
    refine ⟨mulOp_comm (bdd_l hg) (bdd_l hf), ?_⟩
    rw [lOp, star_mulOp (bdd_l hg)]; exact mulOp_comm (bdd_l hg).conj (bdd_l hf)
  have h2 : Comm (aSet Γ μ) b := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨mem_vN.1 hb _ (h1 g hg), ?_⟩
    rw [lOp, star_mulOp (bdd_l hg)]; exact mem_vN.1 hb _ (h1 _ hg.conj)
  exact (mem_vN.1 ha _ h2).symm

/-- The abstract system attached to the cocycles. -/
noncomputable def sys : Sys (HH (mm Γ μ)) where
  S := aSet Γ μ ∪ range fun γ : Γ => uOp μ γ
  A := diag Γ μ
  D := {F | ∃ (B : Set X) (h : B ∈ c.B) (γ : Γ), F = ind (c.B_m B h) γ}
  ξ := xi Γ μ
  hξ := norm_xi
  hD := dense_ind c.B c.B_pi c.B_gen c.B_univ c.B_m
  hDξ := by rintro _ ⟨B, h, γ, rfl⟩; exact ⟨_, inC_c (c.B_m B h) γ, ind_eq _ _⟩
  hA := fun a ha => diag_le ha
  hab := fun a ha b hb => diag_comm ha hb
  v := c.v
  v' := c.v'
  d := c.d
  d' := c.d'
  v_star := fun n => star_cmp _ _ (c.φ_sq n) (c.φ_sq n)
  v_sq := fun n => by rw [v, cmp_mul, cmp_congr _ (MeasurePreserving.id _) (c.φ_sq n), cmp_id]
  v'_star := fun n => star_cmp _ _ (c.φ'_sq n) (c.φ'_sq n)
  v'_sq := fun n => by rw [v', cmp_mul, cmp_congr _ (MeasurePreserving.id _) (c.φ'_sq n), cmp_id]
  d_star := fun n => by rw [d, lOp, star_mulOp (bdd_l (c.bdd_b n))]; simp only [sg_conj]
  d_sq := fun n => by
    rw [d, lOp, mulOp_mul (bdd_l (c.bdd_b n)) (bdd_l (c.bdd_b n))]; simp only [sg_sq]; rw [mulOp_const, one_smul]
  d'_le := fun n F => by
    have := norm_mulOp_le (m := mm Γ μ) (bdd_s (c.bdd_b n)) (fun p => (sg_norm _).le) F
    rwa [one_mul] at this
  v_mem := c.v_mem
  v'_c := c.v'_c
  d_mem := fun n => l_mem_diag (c.bdd_b n)
  d'_c := fun n => inC_s (c.bdd_b n)
  vv := fun n m => by rw [v, v, cmp_mul, cmp_mul]; exact cmp_congr _ _ (c.φ_comm m n)
  v'v' := fun n m => by rw [v', v', cmp_mul, cmp_mul]; exact cmp_congr _ _ (c.φ'_comm m n)
  dv_ne := fun n m h => by
    rw [v, d, lOp, cmp_mulOp (c.mp_φ m) (bdd_l (c.bdd_b n))]; simp only [φ, c.b_ne n m _ h]
  dv := fun n => by
    rw [v, d, lOp, cmp_mulOp (c.mp_φ n) (bdd_l (c.bdd_b n))]; simp only [φ, c.b_flip, sg_not]
    have : mulOp (mm Γ μ) (fun p : X × Γ => - sg (c.b n p.1)) = (-1 : ℂ) • mulOp (mm Γ μ) (fun p : X × Γ => sg (c.b n p.1)) := by
      have h := mulOp_mul (m := mm Γ μ) (.const (-1)) (bdd_l (Γ := Γ) (c.bdd_b n))
      simp only [neg_one_mul] at h
      rw [← h, mulOp_const, smul_mul_assoc, one_mul]
    rw [this, smul_mul_assoc]
    exact (by intro Z; module : ∀ Z : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ), Z = -((-1 : ℂ) • Z)) _
  v_xi := c.v_xi
  d_xi := c.d_xi
  hsum := by
    rintro _ ⟨B, h, γ, rfl⟩
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => c.v_bound n _ γ)
      (((c.B_sum B h).add (c.t_sum γ⁻¹)).mul_left 2)
  hlim := by
    rintro _ ⟨B, h, γ, rfl⟩
    refine squeeze_zero_norm (fun n => c.d_bound n _ γ) ?_
    have := (((Real.continuous_sqrt.tendsto _).comp (c.b_lim γ⁻¹))).const_mul 2
    simpa using this

end Cocy
end PopaMixing
