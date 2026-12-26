module

public import Mathlib
public import PopaMixing.Operators

@[expose] public section

/-! The crossed product of `L^∞(X)` by a countable group, acting on `L²(X × Γ)`. -/
open MeasureTheory Set Filter Topology ComplexConjugate
open scoped ENNReal InnerProductSpace
namespace PopaMixing

variable {Γ X : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
  [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- `μ ⊗ counting measure`. -/
noncomputable abbrev mm (Γ : Type*) [MeasurableSpace Γ] (μ : Measure X) : Measure (X × Γ) :=
  μ.prod Measure.count

section fiber
variable {μ}

lemma ae_mm {P : X × Γ → Prop} : (∀ᵐ p ∂mm Γ μ, P p) ↔ ∀ σ, ∀ᵐ x ∂μ, P (x, σ) := by
  constructor
  · intro h σ
    rw [ae_iff] at h ⊢
    have h1 : mm Γ μ ({x | ¬ P (x, σ)} ×ˢ {σ}) = 0 := by
      refine measure_mono_null ?_ h
      rintro ⟨x, τ⟩ ⟨hx, rfl⟩; exact hx
    simpa [Measure.prod_prod] using h1
  · intro h
    rw [ae_iff]
    refine measure_mono_null (t := ⋃ σ, {x | ¬ P (x, σ)} ×ˢ {σ}) ?_ ?_
    · rintro ⟨x, τ⟩ hx; exact mem_iUnion.2 ⟨τ, hx, rfl⟩
    · refine measure_iUnion_null fun σ => ?_
      rw [Measure.prod_prod, show μ {x | ¬ P (x, σ)} = 0 from h σ, zero_mul]

lemma hext {F G : HH (mm Γ μ)} (h : ∀ σ, ∀ᵐ x ∂μ, F (x, σ) = G (x, σ)) : F = G := Lp.ext (ae_mm.2 h)

lemma ind_fin {B : Set X} (γ : Γ) : mm Γ μ (B ×ˢ {γ}) ≠ ⊤ := by
  rw [Measure.prod_prod]; simp

/-- The indicator vector of `B × {γ}`. -/
noncomputable def ind {B : Set X} (hB : MeasurableSet B) (γ : Γ) : HH (mm Γ μ) :=
  indicatorConstLp 2 (hB.prod (.of_discrete (s := {γ}))) (ind_fin γ) 1

open Classical in
lemma coe_ind {B : Set X} (hB : MeasurableSet B) (γ : Γ) (σ : Γ) :
    ∀ᵐ x ∂μ, (ind hB γ : HH (mm Γ μ)) (x, σ) = if x ∈ B ∧ σ = γ then 1 else 0 := by
  refine (ae_mm (μ := μ) (P := fun p : X × Γ => (ind hB γ : HH (mm Γ μ)) p = if p.1 ∈ B ∧ p.2 = γ then 1 else 0)).1 ?_ σ
  have h0 : (ind hB γ : HH (mm Γ μ)) =ᵐ[mm Γ μ] (B ×ˢ {γ}).indicator fun _ => (1 : ℂ) := indicatorConstLp_coeFn
  filter_upwards [h0] with p hp
  rw [hp]; simp [indicator, mem_prod]

lemma dense_ind (𝓑 : Set (Set X)) (hpi : IsPiSystem 𝓑) (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom 𝓑)
    (huniv : univ ∈ 𝓑) (hm : ∀ B ∈ 𝓑, MeasurableSet B) :
    closure (Submodule.span ℂ {F : HH (mm Γ μ) | ∃ (B : Set X) (h : B ∈ 𝓑) (γ : Γ), F = ind (hm B h) γ} :
      Set (HH (mm Γ μ))) = univ := by
  rw [← Submodule.topologicalClosure_coe, (Submodule.topologicalClosure_eq_top_iff).2, Submodule.top_coe]
  rw [Submodule.eq_bot_iff]
  intro F hF
  have hi : ∀ E, mm Γ μ E ≠ ⊤ → IntegrableOn F E (mm Γ μ) := fun E hE =>
    integrableOn_Lp_of_measure_ne_top F (by norm_num) hE
  have h1 : ∀ B ∈ 𝓑, ∀ γ, ∫ p in B ×ˢ {γ}, F p ∂mm Γ μ = 0 := by
    intro B hB γ
    rw [← L2.inner_indicatorConstLp_one (𝕜 := ℂ) ((hm B hB).prod (.of_discrete (s := {γ}))) (ind_fin γ)]
    exact (Submodule.mem_orthogonal _ _).1 hF _ (Submodule.subset_span ⟨B, hB, γ, rfl⟩)
  have h2 : ∀ B, MeasurableSet B → ∀ γ, ∫ p in B ×ˢ {γ}, F p ∂mm Γ μ = 0 := by
    intro B hB γ
    induction B, hB using MeasurableSpace.induction_on_inter hgen hpi with
    | empty => simp
    | basic B hB => exact h1 B hB γ
    | compl B hB ih =>
      have hd : (univ : Set X) ×ˢ ({γ} : Set Γ) = B ×ˢ {γ} ∪ Bᶜ ×ˢ {γ} := by
        rw [← union_prod, union_compl_self]
      have := h1 univ huniv γ
      rw [hd, setIntegral_union _ (hB.compl.prod .of_discrete) (hi _ (ind_fin γ)) (hi _ (ind_fin γ)), ih,
        zero_add] at this
      · exact this
      · exact Disjoint.set_prod_left disjoint_compl_right _ _
    | iUnion f hd hf ih =>
      rw [iUnion_prod_const, integral_iUnion (fun i => (hf i).prod .of_discrete)
        (fun i j hij => Disjoint.set_prod_left (hd hij) _ _)]
      · simp [ih]
      · rw [← iUnion_prod_const]; exact hi _ (ind_fin γ)
  refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
  refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ hs => hi s hs.ne) fun s hs hs' => ?_
  have hu : s = ⋃ γ : Γ, {x | (x, γ) ∈ s} ×ˢ {γ} := by
    ext ⟨x, γ⟩; simp
  have hsm : ∀ γ : Γ, MeasurableSet {x | (x, γ) ∈ s} := fun γ => measurable_prodMk_right hs
  rw [hu, integral_iUnion (fun γ => (hsm γ).prod .of_discrete)
    (fun i j hij => Disjoint.set_prod_right (by simpa using hij) _ _)]
  · simp [h2 _ (hsm _)]
  · rw [← hu]; exact hi s hs'.ne

/-- All indicator vectors. -/
def inds (Γ : Type*) [Group Γ] [Countable Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ] (μ : Measure X)
    [IsProbabilityMeasure μ] : Set (HH (mm Γ μ)) :=
  {F | ∃ (B : Set X) (h : MeasurableSet B) (γ : Γ), F = ind h γ}

lemma dense_inds : closure (Submodule.span ℂ (inds Γ μ) : Set (HH (mm Γ μ))) = univ := by
  have := dense_ind (Γ := Γ) (μ := μ) {B | MeasurableSet B} (fun s hs t ht _ => hs.inter ht)
    (MeasurableSpace.generateFrom_measurableSet).symm .univ (fun _ h => h)
  exact this

end fiber

variable [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]

/-! ### The operators -/

lemma mp_u (γ : Γ) : MeasurePreserving (fun p : X × Γ => (γ⁻¹ • p.1, γ⁻¹ * p.2)) (mm Γ μ) (mm Γ μ) :=
  (measurePreserving_smul γ⁻¹ μ).prod (measurePreserving_mul_left Measure.count γ⁻¹)

omit [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma mp_r (γ : Γ) : MeasurePreserving (fun p : X × Γ => (p.1, p.2 * γ)) (mm Γ μ) (mm Γ μ) :=
  (MeasurePreserving.id μ).prod (measurePreserving_mul_right Measure.count γ)

/-- The canonical unitaries `(u_γ F)(x,σ) = F(γ⁻¹x, γ⁻¹σ)`. -/
noncomputable def uOp (γ : Γ) : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ) := cmp _ (mp_u μ γ)

/-- Multiplication by a function of the first variable. -/
noncomputable def lOp (Γ : Type*) [MeasurableSpace Γ] (μ : Measure X) (f : X → ℂ) :
    HH (mm Γ μ) →L[ℂ] HH (mm Γ μ) := mulOp _ fun p => f p.1

noncomputable def rOp (γ : Γ) : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ) := cmp _ (mp_r μ γ)
/-- Multiplication by `f(σ⁻¹x)`. -/
noncomputable def sOp (Γ : Type*) [Group Γ] [MeasurableSpace Γ] [MulAction Γ X] (μ : Measure X) (f : X → ℂ) :
    HH (mm Γ μ) →L[ℂ] HH (mm Γ μ) := mulOp _ fun p => f (p.2⁻¹ • p.1)

/-- The operators coming from `L^∞(X)`. -/
def aSet (Γ : Type*) [MeasurableSpace Γ] (μ : Measure X) : Set (HH (mm Γ μ) →L[ℂ] HH (mm Γ μ)) :=
  {T | ∃ f, Bdd f ∧ T = lOp Γ μ f}

/-- The crossed product `L^∞(X) ⋊ Γ`. -/
noncomputable def crossed (Γ : Type*) [Group Γ] [Countable Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
    [MulAction Γ X] (μ : Measure X) [IsProbabilityMeasure μ] [MeasurableConstSMul Γ X]
    [SMulInvariantMeasure Γ X μ] : VonNeumannAlgebra (HH (mm Γ μ)) :=
  vN (aSet Γ μ ∪ range fun γ : Γ => uOp μ γ)

/-- The canonical Cartan subalgebra `L^∞(X)`. -/
noncomputable def diag (Γ : Type*) [MeasurableSpace Γ] (μ : Measure X) : VonNeumannAlgebra (HH (mm Γ μ)) :=
  vN (aSet Γ μ)

variable {μ}

omit [Group Γ] [Countable Γ] [DiscreteMeasurableSpace Γ] [MulAction Γ X] [IsProbabilityMeasure μ]
  [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma bdd_l {f : X → ℂ} (hf : Bdd f) : Bdd fun p : X × Γ => f p.1 := hf.comp measurable_fst

omit [IsProbabilityMeasure μ] [SMulInvariantMeasure Γ X μ] in
lemma bdd_s {f : X → ℂ} (hf : Bdd f) : Bdd fun p : X × Γ => f (p.2⁻¹ • p.1) := by
  refine hf.comp (measurable_from_prod_countable_left fun σ => ?_)
  exact measurable_const_smul σ⁻¹

omit [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma l_apply {f : X → ℂ} (hf : Bdd f) (F : HH (mm Γ μ)) (σ) : ∀ᵐ x ∂μ, lOp Γ μ f F (x, σ) = f x * F (x, σ) :=
  ae_mm.1 (coe_mulOp (bdd_l hf) F) σ
omit [SMulInvariantMeasure Γ X μ] in
lemma s_apply {f : X → ℂ} (hf : Bdd f) (F : HH (mm Γ μ)) (σ) :
    ∀ᵐ x ∂μ, sOp Γ μ f F (x, σ) = f (σ⁻¹ • x) * F (x, σ) :=
  ae_mm.1 (coe_mulOp (bdd_s hf) F) σ
lemma u_apply (γ : Γ) (F : HH (mm Γ μ)) (σ) : ∀ᵐ x ∂μ, uOp μ γ F (x, σ) = F (γ⁻¹ • x, γ⁻¹ * σ) :=
  ae_mm.1 (coe_cmp (mp_u μ γ) F) σ
omit [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma r_apply (γ : Γ) (F : HH (mm Γ μ)) (σ) : ∀ᵐ x ∂μ, rOp μ γ F (x, σ) = F (x, σ * γ) :=
  ae_mm.1 (coe_cmp (mp_r μ γ) F) σ

lemma u_mul (γ δ : Γ) : uOp μ γ * uOp μ δ = uOp μ (γ * δ) := by
  unfold uOp; rw [cmp_mul]; refine cmp_congr _ _ ?_
  ext p <;> simp [mul_smul, mul_assoc]
lemma u_one : uOp μ (1 : Γ) = 1 := by
  unfold uOp; rw [← cmp_id]; refine cmp_congr _ _ ?_; ext p <;> simp
lemma u_star (γ : Γ) : star (uOp μ γ) = uOp μ γ⁻¹ := by
  refine star_cmp _ _ ?_ ?_ <;> ext p <;> simp
omit [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma r_star (γ : Γ) : star (rOp μ γ) = rOp μ γ⁻¹ := by
  refine star_cmp _ _ ?_ ?_ <;> ext p <;> simp

lemma comm_iff {z : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ)} :
    Comm (aSet Γ μ ∪ range fun γ : Γ => uOp μ γ) z ↔
      (∀ f, Bdd f → lOp Γ μ f * z = z * lOp Γ μ f) ∧ ∀ γ, uOp μ γ * z = z * uOp μ γ := by
  constructor
  · intro h
    exact ⟨fun f hf => (h _ (Or.inl ⟨f, hf, rfl⟩)).1, fun γ => (h _ (Or.inr ⟨γ, rfl⟩)).1⟩
  · rintro ⟨h1, h2⟩ s (⟨f, hf, rfl⟩ | ⟨γ, rfl⟩)
    · refine ⟨h1 f hf, ?_⟩
      have : star (lOp Γ μ f) = lOp Γ μ fun x => conj (f x) := star_mulOp (bdd_l hf)
      rw [this]; exact h1 _ hf.conj
    · exact ⟨h2 γ, by simp only [u_star]; exact h2 _⟩

lemma comm_a_iff {z : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ)} :
    Comm (aSet Γ μ) z ↔ ∀ f, Bdd f → lOp Γ μ f * z = z * lOp Γ μ f := by
  constructor
  · intro h f hf; exact (h _ ⟨f, hf, rfl⟩).1
  · rintro h1 s ⟨f, hf, rfl⟩
    refine ⟨h1 f hf, ?_⟩
    have : star (lOp Γ μ f) = lOp Γ μ fun x => conj (f x) := star_mulOp (bdd_l hf)
    rw [this]; exact h1 _ hf.conj

/-- Membership in the commutant of the crossed product. -/
def InC (z : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ)) : Prop := Comm (aSet Γ μ ∪ range fun γ : Γ => uOp μ γ) z

lemma InC.comm {z y : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ)} (hz : InC z) (hy : y ∈ crossed Γ μ) : z * y = y * z :=
  mem_vN.1 hy z hz

lemma InC.mul {z y : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ)} (hz : InC z) (hy : InC y) : InC (z * y) := by
  intro s hs
  refine ⟨?_, ?_⟩
  · rw [← mul_assoc, (hz s hs).1, mul_assoc, (hy s hs).1, mul_assoc]
  · rw [← mul_assoc, (hz s hs).2, mul_assoc, (hy s hs).2, mul_assoc]
lemma InC.add {z y : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ)} (hz : InC z) (hy : InC y) : InC (z + y) := by
  intro s hs
  exact ⟨by rw [mul_add, add_mul, (hz s hs).1, (hy s hs).1], by rw [mul_add, add_mul, (hz s hs).2, (hy s hs).2]⟩
lemma InC.smul {z : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ)} (hz : InC z) (c : ℂ) : InC (c • z) := by
  intro s hs
  exact ⟨by rw [mul_smul_comm, smul_mul_assoc, (hz s hs).1], by rw [mul_smul_comm, smul_mul_assoc, (hz s hs).2]⟩
lemma InC.one : InC (1 : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ)) := fun s _ => ⟨by simp, by simp⟩

lemma inC_r (γ : Γ) : InC (rOp μ γ) := by
  refine comm_iff.2 ⟨fun f hf => ?_, fun δ => ?_⟩
  · exact (cmp_mulOp (mp_r μ γ) (bdd_l hf)).symm
  · unfold uOp rOp; rw [cmp_mul, cmp_mul]; refine cmp_congr _ _ ?_
    ext p <;> simp [mul_assoc]

lemma inC_s {f : X → ℂ} (hf : Bdd f) : InC (sOp Γ μ f) := by
  refine comm_iff.2 ⟨fun g hg => mulOp_comm (bdd_l hg) (bdd_s hf), fun δ => ?_⟩
  unfold uOp sOp
  rw [cmp_mulOp (mp_u μ δ) (bdd_s hf)]
  congr 2; ext p; simp [← mul_smul]

lemma u_mem (γ : Γ) : uOp μ γ ∈ crossed Γ μ := subset_vN (Or.inr ⟨γ, rfl⟩)
lemma l_mem {f : X → ℂ} (hf : Bdd f) : lOp Γ μ f ∈ crossed Γ μ := subset_vN (Or.inl ⟨f, hf, rfl⟩)
omit [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma l_mem_diag {f : X → ℂ} (hf : Bdd f) : lOp Γ μ f ∈ diag Γ μ := subset_vN ⟨f, hf, rfl⟩
lemma diag_le {y} (hy : y ∈ diag Γ μ) : y ∈ crossed Γ μ :=
  vN_mono (by rintro _ ⟨f, hf, rfl⟩; exact l_mem hf) hy

/-- The trace vector. -/
noncomputable def xi (Γ : Type*) [Group Γ] [Countable Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
    (μ : Measure X) [IsProbabilityMeasure μ] : HH (mm Γ μ) := ind .univ 1

omit [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
open Classical in
lemma coe_xi (σ : Γ) : ∀ᵐ x ∂μ, xi Γ μ (x, σ) = if σ = 1 then 1 else 0 := by
  filter_upwards [coe_ind (μ := μ) (Γ := Γ) .univ 1 σ] with x hx
  rw [xi, hx]; simp

omit [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma norm_xi : ‖xi Γ μ‖ = 1 := by
  rw [xi, ind, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp [Measure.real, Measure.prod_prod]

/-- The commutant element which produces an indicator vector from `ξ`. -/
noncomputable def cOp (μ : Measure X) [IsProbabilityMeasure μ] [MeasurableConstSMul Γ X]
    [SMulInvariantMeasure Γ X μ] (B : Set X) (γ : Γ) : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ) :=
  sOp Γ μ (fun x => B.indicator (fun _ => 1) (γ • x)) * rOp μ γ⁻¹

omit [IsProbabilityMeasure μ] [SMulInvariantMeasure Γ X μ] [Countable Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ] in
lemma bdd_ci {B : Set X} (hB : MeasurableSet B) (γ : Γ) : Bdd fun x : X => B.indicator (fun _ => (1 : ℂ)) (γ • x) :=
  (Bdd.ind hB).comp (measurable_const_smul γ)

lemma inC_c {B : Set X} (hB : MeasurableSet B) (γ : Γ) : InC (cOp μ B γ) := (inC_s (bdd_ci hB γ)).mul (inC_r _)

lemma c_apply {B : Set X} (hB : MeasurableSet B) (γ : Γ) (F : HH (mm Γ μ)) (σ) :
    ∀ᵐ x ∂μ, cOp μ B γ F (x, σ) = B.indicator (fun _ => 1) (γ • σ⁻¹ • x) * F (x, σ * γ⁻¹) := by
  filter_upwards [s_apply (bdd_ci hB γ) (rOp μ γ⁻¹ F) σ, r_apply γ⁻¹ F σ] with x h1 h2
  rw [cOp, mulA, h1, h2]

lemma ind_eq {B : Set X} (hB : MeasurableSet B) (γ : Γ) : (ind hB γ : HH (mm Γ μ)) = cOp μ B γ (xi Γ μ) := by
  classical
  refine hext fun σ => ?_
  filter_upwards [coe_ind (μ := μ) hB γ σ, c_apply hB γ (xi Γ μ) σ, coe_xi (μ := μ) (σ * γ⁻¹)] with x h1 h2 h3
  rw [h1, h2, h3]
  by_cases h : σ = γ
  · subst h; by_cases hx : x ∈ B <;> simp [hx]
  · simp [h, mul_inv_eq_one]

/-- `ξ` is separating. -/
lemma sep {y : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ)} (hy : y ∈ crossed Γ μ) (h : y (xi Γ μ) = 0) : y = 0 := by
  refine dense_ext dense_inds ?_
  rintro _ ⟨B, hB, γ, rfl⟩
  rw [ind_eq, ← mulA, ← (inC_c hB γ).comm hy, mulA, h]; simp

/-! ### The trace -/

lemma mp_j : MeasurePreserving (fun p : X × Γ => (p.2⁻¹ • p.1, p.2⁻¹)) (mm Γ μ) (mm Γ μ) := by
  have hm : Measurable fun p : X × Γ => (p.2⁻¹ • p.1, p.2⁻¹) :=
    (measurable_from_prod_countable_left fun σ => measurable_const_smul σ⁻¹).prodMk
      (Measurable.of_discrete.comp measurable_snd)
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  have key : ∀ s : Set (X × Γ), MeasurableSet s → mm Γ μ s = ∑' σ : Γ, μ {x | (x, σ) ∈ s} := by
    intro s hs
    rw [Measure.prod_apply_symm hs, lintegral_count]; rfl
  rw [key _ (hm hs), key _ hs, ← (Equiv.inv Γ).tsum_eq]
  refine tsum_congr fun σ => ?_
  have h1 : MeasurableSet {x | (x, σ) ∈ s} := measurable_prodMk_right hs
  rw [← (measurePreserving_smul σ μ).measure_preimage h1.nullMeasurableSet]
  congr 1; ext x; simp

/-- The modular conjugation. -/
noncomputable def jj (F : HH (mm Γ μ)) : HH (mm Γ μ) := star (cmp _ mp_j F)

lemma j_apply (F : HH (mm Γ μ)) (σ) : ∀ᵐ x ∂μ, jj F (x, σ) = conj (F (σ⁻¹ • x, σ⁻¹)) := by
  refine (ae_mm (μ := μ) (P := fun p : X × Γ => jj F p = conj (F (p.2⁻¹ • p.1, p.2⁻¹)))).1 ?_ σ
  filter_upwards [Lp.coeFn_star (cmp _ mp_j F), coe_cmp mp_j F] with p h1 h2
  rw [jj, h1, Pi.star_apply, h2]; rfl

lemma jj_jj (F : HH (mm Γ μ)) : jj (jj F) = F := by
  refine hext fun σ => ?_
  filter_upwards [j_apply (jj F) σ, (measurePreserving_smul σ⁻¹ μ).quasiMeasurePreserving.ae (j_apply F σ⁻¹)] with x h1 h2
  rw [h1, h2]; simp

lemma inner_jj (F G : HH (mm Γ μ)) : ⟪jj F, jj G⟫_ℂ = ⟪G, F⟫_ℂ := by
  have h1 : ⟪cmp _ mp_j G, cmp _ mp_j F⟫_ℂ = ⟪G, F⟫_ℂ :=
    (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ (mp_j (μ := μ) (Γ := Γ))).inner_map_map G F
  rw [← h1, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star (cmp _ (mp_j (μ := μ) (Γ := Γ)) F), Lp.coeFn_star (cmp _ (mp_j (μ := μ) (Γ := Γ)) G)] with p h1 h2
  rw [jj, jj, h1, h2]; simp [mul_comm]

lemma star_xi {y : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ)} (hy : y ∈ crossed Γ μ) :
    star y (xi Γ μ) = jj (y (xi Γ μ)) := by
  classical
  have key : ∀ F ∈ Submodule.span ℂ (inds Γ μ), ⟪F, star y (xi Γ μ) - jj (y (xi Γ μ))⟫_ℂ = 0 := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, γ, rfl⟩ := hx
      rw [inner_sub_right, sub_eq_zero]
      have e1 : jj (ind hB γ : HH (mm Γ μ)) = star (cOp μ B γ) (xi Γ μ) := by
        have hs : star (cOp μ B γ) = rOp μ γ * sOp Γ μ fun x => conj (B.indicator (fun _ => (1 : ℂ)) (γ • x)) := by
          rw [cOp, star_mul, r_star, inv_inv]; congr 1; exact star_mulOp (bdd_s (bdd_ci hB γ))
        refine hext fun σ => ?_
        rw [hs, mulA]
        filter_upwards [j_apply (ind hB γ : HH (mm Γ μ)) σ,
          (measurePreserving_smul σ⁻¹ μ).quasiMeasurePreserving.ae (coe_ind (μ := μ) hB γ σ⁻¹),
          r_apply γ (sOp Γ μ (fun x => conj (B.indicator (fun _ => (1 : ℂ)) (γ • x))) (xi Γ μ)) σ,
          s_apply (bdd_ci hB γ).conj (xi Γ μ) (σ * γ), coe_xi (μ := μ) (σ * γ)] with x h1 h2 h3 h4 h5
        rw [h1, h2, h3, h4, h5]
        by_cases h : σ⁻¹ = γ
        · subst h; by_cases hx : σ⁻¹ • x ∈ B <;> simp [hx]
        · have : σ * γ ≠ 1 := fun h' => h (inv_eq_of_mul_eq_one_right h')
          simp [h, this]
      have e2 := inner_jj (jj (ind hB γ)) (y (xi Γ μ))
      rw [jj_jj] at e2
      rw [e2, e1, ind_eq, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, ← mulA, ← mulA,
        (inC_c hB γ).comm hy]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hd : Dense (Submodule.span ℂ (inds Γ μ) : Set (HH (mm Γ μ))) := dense_iff_closure_eq.2 dense_inds
  exact sub_eq_zero.1 (hd.eq_zero_of_inner_left (𝕜 := ℂ) fun F hF => inner_eq_zero_symm.1 (key F hF))

/-- The vector state of `ξ` is a trace. -/
lemma trace_xi {a b : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ)} (ha : a ∈ crossed Γ μ) (hb : b ∈ crossed Γ μ) :
    ⟪xi Γ μ, (a * b) (xi Γ μ)⟫_ℂ = ⟪xi Γ μ, (b * a) (xi Γ μ)⟫_ℂ := by
  have h : ∀ (a b : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ)), ⟪xi Γ μ, (a * b) (xi Γ μ)⟫_ℂ = ⟪star a (xi Γ μ), b (xi Γ μ)⟫_ℂ := by
    intro a b; rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]; rfl
  rw [h, h, star_xi ha, star_xi hb, ← jj_jj (b (xi Γ μ)), inner_jj, jj_jj]

end PopaMixing
