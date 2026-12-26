module

public import Mathlib
public import PopaMixing.CrossedProduct

@[expose] public section

/-! Factoriality, maximality and regularity of the canonical Cartan subalgebra. -/
open MeasureTheory Set Filter Topology ComplexConjugate
open scoped ENNReal InnerProductSpace
namespace PopaMixing

variable {Γ X : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
  [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]

/-- An element of the crossed product commuting with `L^∞(X)` is a multiplication operator. -/
lemma masa [StandardBorelSpace X] (hfree : ∀ γ : Γ, γ ≠ 1 → ∀ᵐ x ∂μ, γ • x ≠ x)
    {y : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ)} (hy : y ∈ crossed Γ μ)
    (hc : ∀ f, Bdd f → lOp Γ μ f * y = y * lOp Γ μ f) : ∃ k, Bdd k ∧ y = lOp Γ μ k := by
  classical
  set η := y (xi Γ μ) with hη
  let f0 : X → ℂ := fun x => (Real.arctan (embeddingReal X x) : ℂ)
  have hf0 : Bdd f0 := by
    refine ⟨Complex.measurable_ofReal.comp (Real.measurable_arctan.comp (measurable_embeddingReal X)), Real.pi, fun x => ?_⟩
    simp only [f0, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 := Real.neg_pi_div_two_lt_arctan (embeddingReal X x)
    have h2 := Real.arctan_lt_pi_div_two (embeddingReal X x)
    have h3 := Real.pi_pos
    constructor <;> linarith
  have hinj : Function.Injective f0 := fun a b h =>
    (measurableEmbedding_embeddingReal X).injective (Real.arctan_injective (Complex.ofReal_injective h))
  have e1 : lOp Γ μ f0 η = sOp Γ μ f0 η := by
    have h0 : lOp Γ μ f0 (xi Γ μ) = sOp Γ μ f0 (xi Γ μ) := by
      refine hext fun σ => ?_
      filter_upwards [l_apply hf0 (xi Γ μ) σ, s_apply hf0 (xi Γ μ) σ, coe_xi (μ := μ) σ] with x h1 h2 h3
      rw [h1, h2, h3]; by_cases h : σ = 1 <;> simp [h]
    rw [hη, ← mulA, hc f0 hf0, mulA, h0, ← mulA, ← (inC_s hf0).comm hy, mulA]
  have hsupp : ∀ σ : Γ, σ ≠ 1 → ∀ᵐ x ∂μ, η (x, σ) = 0 := by
    intro σ hσ
    have h0 := s_apply hf0 η σ
    rw [← e1] at h0
    filter_upwards [l_apply hf0 η σ, h0, hfree σ⁻¹ (inv_ne_one.2 hσ)] with x h1 h2 h3
    rw [h1] at h2
    by_contra h
    exact h3 (hinj (mul_right_cancel₀ h h2)).symm
  let k0 : X → ℂ := fun x => η (x, 1)
  have hk0 : Measurable k0 := (Lp.stronglyMeasurable η).measurable.comp measurable_prodMk_right
  have hy1 : ∀ {B : Set X} (hB : MeasurableSet B) (γ σ : Γ), ∀ᵐ x ∂μ,
      y (ind hB γ) (x, σ) = k0 x * (ind hB γ : HH (mm Γ μ)) (x, σ) := by
    intro B hB γ σ
    have e : y (ind hB γ) = cOp μ B γ η := by rw [ind_eq, ← mulA, ← (inC_c hB γ).comm hy, mulA]
    rw [e]
    by_cases h : σ = γ
    · subst h
      filter_upwards [c_apply hB σ η σ, coe_ind (μ := μ) hB σ σ] with x h1 h2
      rw [h1, h2]; by_cases hx : x ∈ B <;> simp [hx, k0]
    · filter_upwards [c_apply hB γ η σ, coe_ind (μ := μ) hB γ σ, hsupp (σ * γ⁻¹) (by rwa [Ne, mul_inv_eq_one])] with x h1 h2 h3
      rw [h1, h2, h3]; simp [h]
  let B : Set X := {x | ‖y‖ + 1 ≤ ‖k0 x‖}
  have hB : MeasurableSet B := measurableSet_le measurable_const hk0.norm
  have hBz : ∀ᵐ x ∂μ, x ∉ B := by
    have h1 : ‖(ind hB 1 : HH (mm Γ μ))‖ ≤ (‖y‖ + 1)⁻¹ * ‖y (ind hB 1)‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul (ae_mm.2 fun σ => ?_)
      filter_upwards [hy1 hB 1 σ, coe_ind (μ := μ) hB (1 : Γ) σ] with x h1 h2
      rw [h1, h2]
      by_cases hx : x ∈ B ∧ σ = 1
      · have : 0 < ‖y‖ + 1 := by positivity
        rw [if_pos hx, norm_one, mul_one, ← div_eq_inv_mul, le_div_iff₀ this, one_mul]; exact hx.1
      · simp [hx]
    have h2 := y.le_opNorm (ind hB 1 : HH (mm Γ μ))
    have h3 : ‖(ind hB 1 : HH (mm Γ μ))‖ = 0 := by
      have hp : 0 < ‖y‖ + 1 := by positivity
      rw [← div_eq_inv_mul, le_div_iff₀ hp] at h1
      nlinarith [norm_nonneg (ind hB 1 : HH (mm Γ μ))]
    rw [norm_eq_zero] at h3
    have h4 := ae_mm.1 (Lp.coeFn_zero ℂ 2 (mm Γ μ)) 1
    filter_upwards [coe_ind (μ := μ) hB (1 : Γ) 1, h4] with x h5 h6
    intro hx
    rw [h3, h6] at h5
    simp [hx] at h5
  let k : X → ℂ := Bᶜ.indicator k0
  have hk : Bdd k := by
    refine ⟨hk0.indicator hB.compl, ‖y‖ + 1, fun x => ?_⟩
    by_cases hx : x ∈ B
    · simp only [k, indicator, mem_compl_iff, hx, not_true, if_false, norm_zero]; positivity
    · simp only [k, indicator, mem_compl_iff, hx, not_false_iff, if_true]
      exact (not_le.1 hx).le
  refine ⟨k, hk, dense_ext dense_inds ?_⟩
  rintro _ ⟨C, hC, γ, rfl⟩
  refine hext fun σ => ?_
  filter_upwards [hy1 hC γ σ, l_apply hk (ind hC γ : HH (mm Γ μ)) σ, hBz] with x h1 h2 h3
  rw [h1, h2]; simp [k, h3]

/-- Triviality of the center, from ergodicity. -/
lemma factor [StandardBorelSpace X] (hfree : ∀ γ : Γ, γ ≠ 1 → ∀ᵐ x ∂μ, γ • x ≠ x)
    (herg : ∀ B : Set X, MeasurableSet B → (∀ γ : Γ, ∀ᵐ x ∂μ, γ • x ∈ B ↔ x ∈ B) → (∀ᵐ x ∂μ, x ∈ B) ∨ ∀ᵐ x ∂μ, x ∉ B)
    {y : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ)} (hy : y ∈ crossed Γ μ)
    (hc : ∀ z ∈ crossed Γ μ, z * y = y * z) : ∃ c : ℂ, y = c • 1 := by
  classical
  obtain ⟨k, hk, rfl⟩ := masa hfree hy fun f hf => hc _ (l_mem hf)
  have hinv : ∀ γ : Γ, ∀ᵐ x ∂μ, k (γ⁻¹ • x) = k x := by
    intro γ
    have h1 := hc _ (u_mem (μ := μ) γ)
    have h2 : (uOp μ γ * lOp Γ μ k) (xi Γ μ) = (lOp Γ μ k * uOp μ γ) (xi Γ μ) := by rw [h1]
    rw [mulA, mulA] at h2
    have hq : ∀ {P : X → Prop}, (∀ᵐ x ∂μ, P x) → ∀ᵐ x ∂μ, P (γ⁻¹ • x) := fun h =>
      (measurePreserving_smul γ⁻¹ μ).quasiMeasurePreserving.ae h
    have h3 := u_apply γ (lOp Γ μ k (xi Γ μ)) γ
    rw [h2] at h3
    filter_upwards [h3, l_apply hk (uOp μ γ (xi Γ μ)) γ, u_apply γ (xi Γ μ) γ,
      hq (l_apply hk (xi Γ μ) (γ⁻¹ * γ)), hq (coe_xi (μ := μ) (γ⁻¹ * γ))] with x a1 a2 a3 a4 a5
    rw [a2, a3, a4, a5] at a1
    simpa using a1.symm
  obtain ⟨c, hc'⟩ : ∃ c, k =ᵐ[μ] Function.const X c := by
    refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
    refine herg (k ⁻¹' U) (hk.1 hU) fun γ => ?_
    filter_upwards [hinv γ⁻¹] with x hx
    rw [inv_inv] at hx
    simp only [mem_preimage, hx]
  refine ⟨c, ContinuousLinearMap.ext fun F => hext fun σ => ?_⟩
  filter_upwards [l_apply hk F σ, hc', ae_mm.1 (Lp.coeFn_smul c F) σ] with x h1 h2 h3
  rw [h1, h2, smulA, oneA, h3]; rfl

/-- The crossed product by an infinite group is infinite dimensional. -/
lemma infinite_dim [Infinite Γ] : ¬ FiniteDimensional ℂ (crossed Γ μ).toStarSubalgebra := by
  classical
  intro hfd
  have hli : LinearIndependent ℂ fun γ : Γ => (⟨uOp μ γ, u_mem γ⟩ : (crossed Γ μ).toStarSubalgebra) := by
    let ev : (crossed Γ μ).toStarSubalgebra →ₗ[ℂ] HH (mm Γ μ) :=
      { toFun := fun y => y.1 (xi Γ μ), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    refine LinearIndependent.of_comp ev ?_
    have ho : Orthonormal ℂ fun γ : Γ => uOp μ γ (xi Γ μ) := by
      refine ⟨fun γ => (norm_cmp (mp_u μ γ) _).trans norm_xi, fun γ δ hγδ => ?_⟩
      change ⟪uOp μ γ (xi Γ μ), uOp μ δ (xi Γ μ)⟫_ℂ = 0
      rw [L2.inner_def]
      refine integral_eq_zero_of_ae (ae_mm.2 fun σ => ?_)
      have hq : ∀ (γ : Γ) {P : X → Prop}, (∀ᵐ x ∂μ, P x) → ∀ᵐ x ∂μ, P (γ⁻¹ • x) := fun γ _ h =>
        (measurePreserving_smul γ⁻¹ μ).quasiMeasurePreserving.ae h
      filter_upwards [u_apply γ (xi Γ μ) σ, u_apply δ (xi Γ μ) σ, hq γ (coe_xi (μ := μ) (γ⁻¹ * σ)),
        hq δ (coe_xi (μ := μ) (δ⁻¹ * σ))] with x h1 h2 h3 h4
      rw [h1, h2, h3, h4]
      by_cases h5 : γ⁻¹ * σ = 1
      · have h6 : δ⁻¹ * σ ≠ 1 := fun h6 => hγδ (by
          rw [inv_mul_eq_one] at h5 h6; rw [h5, h6])
        simp [h6]
      · simp [h5]
    exact ho.linearIndependent
  exact not_finite_iff_infinite.2 ‹Infinite Γ› hli.finite

/-- `L^∞(X)` is regular: its normalizer generates the crossed product. -/
lemma regular {y : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ)} (hy : y ∈ crossed Γ μ) :
    y ∈ vN {u : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ) | u ∈ crossed Γ μ ∧ u * star u = 1 ∧ star u * u = 1 ∧
      ∀ a, a ∈ diag Γ μ ↔ u * a * star u ∈ diag Γ μ} := by
  set N := {u : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ) | u ∈ crossed Γ μ ∧ u * star u = 1 ∧ star u * u = 1 ∧
      ∀ a, a ∈ diag Γ μ ↔ u * a * star u ∈ diag Γ μ}
  -- conjugation by a canonical unitary
  have hconj : ∀ γ : Γ, ∀ a ∈ diag Γ μ, uOp μ γ * a * uOp μ γ⁻¹ ∈ diag Γ μ := by
    intro γ a ha
    refine mem_vN.2 fun z hz => ?_
    have h1 : uOp μ γ * uOp μ γ⁻¹ = 1 := by rw [u_mul, mul_inv_cancel, u_one]
    have h1' : uOp μ γ⁻¹ * uOp μ γ = 1 := by rw [u_mul, inv_mul_cancel, u_one]
    have h2 : Comm (aSet Γ μ) (uOp μ γ⁻¹ * z * uOp μ γ) := by
      refine comm_a_iff.2 fun f hf => ?_
      have hf' : Bdd fun x => f (γ⁻¹ • x) := hf.comp (measurable_const_smul γ⁻¹)
      have h3 : uOp μ γ * lOp Γ μ f = lOp Γ μ (fun x => f (γ⁻¹ • x)) * uOp μ γ := cmp_mulOp (mp_u μ γ) (bdd_l hf)
      have h4 : lOp Γ μ f * uOp μ γ⁻¹ = uOp μ γ⁻¹ * lOp Γ μ (fun x => f (γ⁻¹ • x)) := by
        calc _ = uOp μ γ⁻¹ * (uOp μ γ * lOp Γ μ f) * uOp μ γ⁻¹ := by rw [← mul_assoc, h1', one_mul]
          _ = _ := by rw [h3, mul_assoc, mul_assoc, h1, mul_one]
      have h5 := comm_a_iff.1 hz _ hf'
      calc _ = (lOp Γ μ f * uOp μ γ⁻¹) * z * uOp μ γ := by simp only [mul_assoc]
        _ = uOp μ γ⁻¹ * (lOp Γ μ (fun x => f (γ⁻¹ • x)) * z) * uOp μ γ := by rw [h4]; simp only [mul_assoc]
        _ = uOp μ γ⁻¹ * z * (lOp Γ μ (fun x => f (γ⁻¹ • x)) * uOp μ γ) := by rw [h5]; simp only [mul_assoc]
        _ = _ := by rw [← h3]; simp only [mul_assoc]
    have h6 := mem_vN.1 ha _ h2
    calc z * (uOp μ γ * a * uOp μ γ⁻¹)
        = (uOp μ γ * uOp μ γ⁻¹) * z * (uOp μ γ * a * uOp μ γ⁻¹) := by rw [h1, one_mul]
      _ = uOp μ γ * ((uOp μ γ⁻¹ * z * uOp μ γ) * a) * uOp μ γ⁻¹ := by simp only [mul_assoc]
      _ = uOp μ γ * a * uOp μ γ⁻¹ * z * (uOp μ γ * uOp μ γ⁻¹) := by rw [h6]; simp only [mul_assoc]
      _ = _ := by rw [h1, mul_one]
  have hu : ∀ γ : Γ, uOp μ γ ∈ N := by
    intro γ
    have h1 : uOp μ γ * uOp μ γ⁻¹ = 1 := by rw [u_mul, mul_inv_cancel, u_one]
    have h1' : uOp μ γ⁻¹ * uOp μ γ = 1 := by rw [u_mul, inv_mul_cancel, u_one]
    refine ⟨u_mem γ, by rw [u_star, h1], by rw [u_star, h1'], fun a => ?_⟩
    rw [u_star]
    refine ⟨hconj γ a, fun h => ?_⟩
    have := hconj γ⁻¹ _ h
    rw [inv_inv] at this
    convert this using 1
    calc a = (uOp μ γ⁻¹ * uOp μ γ) * a * (uOp μ γ⁻¹ * uOp μ γ) := by rw [h1', one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  have hw : ∀ w : X → ℂ, Bdd w → (∀ x, w x * conj (w x) = 1) → lOp Γ μ w ∈ N := by
    intro w hw h1
    have hs : star (lOp Γ μ w) = lOp Γ μ fun x => conj (w x) := star_mulOp (bdd_l hw)
    have e1 : lOp Γ μ w * star (lOp Γ μ w) = 1 := by
      rw [hs]; unfold lOp; rw [mulOp_mul (bdd_l hw) (bdd_l hw.conj)]
      simp only [h1, mulOp_const, one_smul]
    have e2 : star (lOp Γ μ w) * lOp Γ μ w = 1 := by
      rw [← e1, hs]; exact mulOp_comm (bdd_l hw.conj) (bdd_l hw)
    refine ⟨l_mem hw, e1, e2, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
    · exact mul_mem (mul_mem (l_mem_diag hw) ha) (star_mem (l_mem_diag hw))
    · have := mul_mem (mul_mem (star_mem (l_mem_diag (Γ := Γ) (μ := μ) hw)) ha) (l_mem_diag hw)
      convert this using 1
      calc a = (star (lOp Γ μ w) * lOp Γ μ w) * a * (star (lOp Γ μ w) * lOp Γ μ w) := by rw [e2, one_mul, mul_one]
        _ = _ := by simp only [mul_assoc]
  refine vN_mono ?_ hy
  -- real functions bounded by one, then all bounded functions
  have hr : ∀ g : X → ℝ, Measurable g → (∀ x, |g x| ≤ 1) → lOp Γ μ (fun x => (g x : ℂ)) ∈ vN N := by
    intro g hg h1
    let w : X → ℂ := fun x => g x + Real.sqrt (1 - g x ^ 2) * Complex.I
    have hn : ∀ x, w x * conj (w x) = 1 := by
      intro x
      have h2 : Real.sqrt (1 - g x ^ 2) ^ 2 = 1 - g x ^ 2 := Real.sq_sqrt (by nlinarith [abs_le.1 (h1 x)])
      have h3 : ((Real.sqrt (1 - g x ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (g x : ℂ) ^ 2 := by exact_mod_cast h2
      simp only [w, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      linear_combination h3 - ((Real.sqrt (1 - g x ^ 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq
    have hwB : Bdd w := by
      refine ⟨by fun_prop, 1, fun x => ?_⟩
      have := congrArg norm (hn x)
      rw [norm_mul, RCLike.norm_conj, norm_one] at this
      nlinarith [norm_nonneg (w x)]
    have hN := subset_vN (hw w hwB hn)
    have h4 : lOp Γ μ (fun x => (g x : ℂ)) = (1 / 2 : ℂ) • (lOp Γ μ w + star (lOp Γ μ w)) := by
      have hs : star (lOp Γ μ w) = lOp Γ μ fun x => conj (w x) := star_mulOp (bdd_l hwB)
      rw [hs, ← smul_one_mul (1 / 2 : ℂ) (lOp Γ μ w + _), ← mulOp_const]
      unfold lOp
      rw [mulOp_add (bdd_l hwB) (bdd_l hwB.conj), mulOp_mul (.const _) ((bdd_l hwB).add (bdd_l hwB.conj))]
      congr 1; ext p
      simp only [w, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [h4]; exact smul_mem_vN _ (add_mem hN (star_mem hN))
  rintro s (⟨f, hf, rfl⟩ | ⟨γ, rfl⟩)
  · obtain ⟨hfm, C, hC⟩ := id hf
    let D := |C| + 1
    have hD : 0 < D := by positivity
    have hle : ∀ x, ‖f x‖ ≤ D := fun x => (hC x).trans ((le_abs_self C).trans (by simp [D]))
    have a1 := hr (fun x => (f x).re / D) (by fun_prop) fun x => by
      rw [abs_div, abs_of_pos hD, div_le_one hD]; exact (Complex.abs_re_le_norm _).trans (hle x)
    have a2 := hr (fun x => (f x).im / D) (by fun_prop) fun x => by
      rw [abs_div, abs_of_pos hD, div_le_one hD]; exact (Complex.abs_im_le_norm _).trans (hle x)
    have b1 : Bdd fun x : X => (((f x).re / D : ℝ) : ℂ) := ⟨by fun_prop, 1, fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hD, div_le_one hD]
      exact (Complex.abs_re_le_norm _).trans (hle x)⟩
    have b2 : Bdd fun x : X => (((f x).im / D : ℝ) : ℂ) := ⟨by fun_prop, 1, fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hD, div_le_one hD]
      exact (Complex.abs_im_le_norm _).trans (hle x)⟩
    have h4 : lOp Γ μ f = (D : ℂ) • lOp Γ μ (fun x => (((f x).re / D : ℝ) : ℂ)) +
        ((D : ℂ) * Complex.I) • lOp Γ μ (fun x => (((f x).im / D : ℝ) : ℂ)) := by
      rw [← smul_one_mul (D : ℂ) (lOp Γ μ _), ← smul_one_mul ((D : ℂ) * Complex.I) (lOp Γ μ _), ← mulOp_const, ← mulOp_const]
      unfold lOp
      rw [mulOp_mul (.const _) (bdd_l b1), mulOp_mul (.const _) (bdd_l b2),
        mulOp_add ((Bdd.const _).mul (bdd_l b1)) ((Bdd.const _).mul (bdd_l b2))]
      congr 1; ext p
      have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
      conv_lhs => rw [← Complex.re_add_im (f p.1)]
      push_cast; field_simp
    rw [h4]; exact add_mem (smul_mem_vN _ a1) (smul_mem_vN _ a2)
  · exact subset_vN (hu γ)

end PopaMixing
