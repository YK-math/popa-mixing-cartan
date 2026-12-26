module

public import Mathlib
public import PopaMixing.Mixing
public import PopaMixing.CocycleExists
public import PopaMixing.NonAmenable

@[expose] public section

/-! The main theorems. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace PopaMixing

section gen
variable {Γ X : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
  [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [Group Γ] [Countable Γ] [DiscreteMeasurableSpace Γ] [IsProbabilityMeasure μ] in
lemma mulOps_eq : mulOps Γ μ = aSet Γ μ := by
  ext T; constructor
  · rintro ⟨f, h1, h2, h3⟩
    exact ⟨f, ⟨h1, h2⟩, ContinuousLinearMap.ext fun F => Lp.ext ((h3 F).trans (coe_mulOp (bdd_l ⟨h1, h2⟩) F).symm)⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf.1, hf.2, coe_mulOp (bdd_l hf)⟩

variable [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]

lemma trans_iff {γ : Γ} {T : HH (mm Γ μ) →L[ℂ] HH (mm Γ μ)} : IsTranslation Γ μ γ T ↔ T = uOp μ γ := by
  constructor
  · intro h; exact ContinuousLinearMap.ext fun F => Lp.ext ((h F).trans (coe_cmp (mp_u μ γ) F).symm)
  · rintro rfl; exact coe_cmp (mp_u μ γ)

lemma crossed_eq : crossedProduct Γ μ = crossed Γ μ := by
  have : {T | ∃ γ : Γ, IsTranslation Γ μ γ T} = range fun γ : Γ => uOp μ γ := by
    ext T; simp only [mem_ofPred_eq, trans_iff, mem_range, eq_comm]
  rw [crossedProduct, crossed, mulOps_eq, this]

omit [Group Γ] [Countable Γ] [DiscreteMeasurableSpace Γ] [IsProbabilityMeasure μ] [MulAction Γ X]
  [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] in
lemma base_eq : baseAlgebra Γ μ = diag Γ μ := by rw [baseAlgebra, diag, mulOps_eq]

lemma cartan_diag [StandardBorelSpace X] (hfree : ∀ γ : Γ, γ ≠ 1 → ∀ᵐ x ∂μ, γ • x ≠ x) :
    IsCartan (crossed Γ μ) (diag Γ μ) where
  le _ h := diag_le h
  masa y hy := by
    refine ⟨fun h a ha => Cocy.diag_comm ha h, fun h => ?_⟩
    obtain ⟨k, hk, rfl⟩ := masa hfree hy fun f hf => h _ (l_mem_diag hf)
    exact l_mem_diag hk
  regular _ hy := regular hy

lemma ii1 [Infinite Γ] [StandardBorelSpace X] (hfree : ∀ γ : Γ, γ ≠ 1 → ∀ᵐ x ∂μ, γ • x ≠ x)
    (herg : ∀ B : Set X, MeasurableSet B → (∀ γ : Γ, ∀ᵐ x ∂μ, γ • x ∈ B ↔ x ∈ B) → (∀ᵐ x ∂μ, x ∈ B) ∨ ∀ᵐ x ∂μ, x ∉ B) :
    IsIIOneFactor (crossed Γ μ) where
  factor _ hy hc := factor hfree herg hy hc
  infinite := infinite_dim
  trace := ⟨xi Γ μ, norm_xi, fun _ ha _ hb => trace_xi ha hb, fun _ hy h => sep hy h⟩

end gen

section transport
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Cartan subalgebras are carried to Cartan subalgebras. -/
lemma IsCartan.map {M A C : VonNeumannAlgebra H} (h : IsCartan M A) {V : H →L[ℂ] H} (h1 : V * star V = 1)
    (h2 : star V * V = 1) (hM : ∀ y, y ∈ M ↔ V * y * star V ∈ M) (hC : ∀ y, y ∈ A ↔ V * y * star V ∈ C) :
    IsCartan M C := by
  have e : ∀ y, V * (star V * y * V) * star V = y := fun y => by
    calc _ = (V * star V) * y * (V * star V) := by simp only [mul_assoc]
      _ = _ := by rw [h1, one_mul, mul_one]
  have m : ∀ x y, (V * x * star V) * (V * y * star V) = V * (x * y) * star V := fun x y => by
    calc _ = V * x * (star V * V) * y * star V := by simp only [mul_assoc]
      _ = _ := by rw [h2, mul_one]; simp only [mul_assoc]
  have mL : ∀ x y, V * (x * (star V * y * V)) * star V = (V * x * star V) * y := fun x y => by rw [← m, e]
  have mR : ∀ x y, V * ((star V * y * V) * x) * star V = y * (V * x * star V) := fun x y => by rw [← m, e]
  have mB : ∀ x y, V * ((star V * x * V) * (star V * y * V)) * star V = x * y := fun x y => by rw [mL, e]
  have st : ∀ x, star (V * x * star V) = V * star x * star V := fun x => by simp only [star_mul, star_star, mul_assoc]
  have hM' : ∀ y, y ∈ M ↔ star V * y * V ∈ M := fun y => by rw [hM (star V * y * V), e]
  have hC' : ∀ y, y ∈ C ↔ star V * y * V ∈ A := fun y => by rw [hC (star V * y * V), e]
  have inj : ∀ x y, V * x * star V = V * y * star V → x = y := fun x y hxy => by
    have := congrArg (fun z => star V * z * V) hxy
    have e' : ∀ y, star V * (V * y * star V) * V = y := fun y => by
      calc _ = (star V * V) * y * (star V * V) := by simp only [mul_assoc]
        _ = _ := by rw [h2, one_mul, mul_one]
    simpa only [e'] using this
  refine ⟨fun a ha => (hM' a).2 (h.le _ ((hC' a).1 ha)), fun y hy => ?_, fun y hy => ?_⟩
  · rw [hC', h.masa _ ((hM' y).1 hy)]
    constructor
    · intro hc a ha
      have := congrArg (fun z => V * z * star V) (hc _ ((hC' a).1 ha))
      simp only [mB] at this; exact this
    · intro hc a ha
      refine inj _ _ ?_
      rw [mL, mR]; exact hc _ ((hC a).1 ha)
  · have h3 := h.regular _ ((hM' y).1 hy)
    refine mem_vN.2 fun z hz => ?_
    have h4 := mem_vN.1 h3 (star V * z * V) (fun u hu => ?_)
    · have := congrArg (fun z => V * z * star V) h4
      simp only [mB] at this; exact this
    · obtain ⟨u1, u2, u3, u4⟩ := hu
      have hu' : V * u * star V ∈ normalizer M C := by
        refine ⟨(hM u).1 u1, ?_, ?_, fun a => ?_⟩
        · rw [st, m, u2, mul_one, h1]
        · rw [st, m, u3, mul_one, h1]
        · rw [hC', u4, hC, st]
          have : V * (u * (star V * a * V) * star u) * star V = V * u * star V * a * (V * star u * star V) := by
            simp only [mul_assoc]
          rw [this]
      have h5 := hz _ hu'
      refine ⟨inj _ _ ?_, inj _ _ ?_⟩
      · rw [mL, mR]; exact h5.1
      · rw [mL, mR, ← st]; exact h5.2

namespace Sys
variable (s : Sys H)

lemma approx (I) : ApproxInnerImage (vN s.S) s.A (s.C I) := by
  refine ⟨s.V I, s.V_u2 I, s.V_u1 I, fun y => ⟨s.V_mem I, fun h => ?_⟩, fun y => by rw [mem_C, V_conj],
    P I s.w, fun N => ⟨s.Pw_mem I N, P_u2 s.w_u2 N, P_u1 s.w_u1 N⟩, fun y hy => s.approx_inner I hy⟩
  have := s.V_mem' I h
  rwa [V_conj] at this

lemma cartan (h : IsCartan (vN s.S) s.A) (I) : IsCartan (vN s.S) (s.C I) := by
  obtain ⟨V, h1, h2, h3, h4, -⟩ := s.approx I
  exact h.map h1 h2 h3 h4
end Sys
end transport

/-- The generators of the crossed product exist for every measure preserving action: the multiplication operators and
the translations. -/
theorem exists_generators {Γ X : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
    [MeasurableSpace X] [MulAction Γ X] [MeasurableConstSMul Γ X] (μ : Measure X) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure Γ X μ] :
    (∀ f : X → ℂ, Measurable f → (∃ c : ℝ, ∀ x, ‖f x‖ ≤ c) →
      ∃ T ∈ mulOps Γ μ, ∀ F, T F =ᵐ[μ.prod Measure.count] fun p => f p.1 * F p) ∧
    ∀ γ : Γ, ∃ T, IsTranslation Γ μ γ T :=
  ⟨fun f h1 h2 => ⟨lOp Γ μ f, ⟨f, h1, h2, coe_mulOp (bdd_l ⟨h1, h2⟩)⟩, coe_mulOp (bdd_l ⟨h1, h2⟩)⟩,
    fun γ => ⟨uOp μ γ, trans_iff.2 rfl⟩⟩

/-- **Main theorem.** The group `Γ = F₂ × ⨁ₙ (ℤ/2)ⁿ⁺¹` has an essentially free mixing measure preserving action on a
standard probability space without atoms such that `M = L^∞(X) ⋊ Γ` is a II₁ factor with Cartan subalgebras `C I`,
`I ⊆ ℕ`, for which `C I` and `C J` are conjugate by a unitary of `M` if and only if `I` and `J` differ in finitely
many elements. Here `C ∅ = L^∞(X)`, and each `C I` is the image of `L^∞(X)` under an approximately inner automorphism. -/
theorem mixing_action_cartan :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (_ : MulAction Grp X) (μ : Measure X),
      IsProbabilityMeasure μ ∧ (∀ x, μ {x} = 0) ∧ (∀ γ : Grp, MeasurePreserving (fun x : X => γ • x) μ μ) ∧
      IsEssFree Grp μ ∧ IsMixing Grp μ ∧ IsIIOneFactor (crossedProduct Grp μ) ∧
      ∃ C : Set ℕ → VonNeumannAlgebra (L2 Grp μ), C ∅ = baseAlgebra Grp μ ∧
        (∀ I, IsCartan (crossedProduct Grp μ) (C I)) ∧
        (∀ I, ApproxInnerImage (crossedProduct Grp μ) (baseAlgebra Grp μ) (C I)) ∧
        ∀ I J, UConj (crossedProduct Grp μ) (C I) (C J) ↔ (symmDiff I J).Finite := by
  refine ⟨Xs, inferInstance, inferInstance, inferInstance, mu, inferInstance, fun x => measure_singleton x,
    fun γ => measurePreserving_smul γ mu, fun γ h => free_mu h, fun A B hA hB => mixing hA hB, ?_⟩
  rw [crossed_eq, base_eq]
  have hf : ∀ γ : Grp, γ ≠ 1 → ∀ᵐ x ∂mu, γ • x ≠ x := fun γ h => free_mu h
  exact ⟨ii1 hf fun B hB h => ergodic hB h, cocy.sys.C, cocy.sys.C_empty, cocy.sys.cartan (cartan_diag hf),
    cocy.sys.approx, fun I J => cocy.sys.conj_iff⟩

/-- Sets of natural numbers with pairwise infinite symmetric differences. -/
lemma sep_sets {S T : Set ℕ} (h : S ≠ T) :
    ¬ (symmDiff {m : ℕ | m.unpair.1 ∈ S} {m : ℕ | m.unpair.1 ∈ T}).Finite := by
  obtain ⟨n, hn⟩ : ∃ n, ¬ (n ∈ S ↔ n ∈ T) := by
    by_contra hc; push Not at hc; exact h (Set.ext hc)
  refine (infinite_of_injective_forall_mem (f := fun k : ℕ => Nat.pair n k) (fun a b hab => ?_) fun k => ?_).not_finite
  · exact (Nat.pair_eq_pair.1 hab).2
  · simp only [mem_symmDiff, mem_ofPred_eq, Nat.unpair_pair]; tauto

/-- There is a mixing essentially free action of a non-amenable group for which the II₁ factor
`L^∞(X) ⋊ Γ` has continuum many Cartan subalgebras (one for each `S ⊆ ℕ`), no two of which are unitarily conjugate. -/
theorem continuum_many_cartan :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (_ : MulAction Grp X) (μ : Measure X),
      IsProbabilityMeasure μ ∧ (∀ x, μ {x} = 0) ∧ (∀ γ : Grp, MeasurePreserving (fun x : X => γ • x) μ μ) ∧
      IsEssFree Grp μ ∧ IsMixing Grp μ ∧ IsIIOneFactor (crossedProduct Grp μ) ∧
      ∃ C : Set ℕ → VonNeumannAlgebra (L2 Grp μ), (∀ S, IsCartan (crossedProduct Grp μ) (C S)) ∧
        ∀ S T, S ≠ T → ¬ UConj (crossedProduct Grp μ) (C S) (C T) := by
  obtain ⟨X, i1, i2, i3, μ, h1, h2, h3, h4, h5, h6, C, -, c2, -, c4⟩ := mixing_action_cartan
  exact ⟨X, i1, i2, i3, μ, h1, h2, h3, h4, h5, h6, fun S => C {m | m.unpair.1 ∈ S}, fun S => c2 _,
    fun S T h hc => sep_sets h ((c4 _ _).1 hc)⟩

end PopaMixing
