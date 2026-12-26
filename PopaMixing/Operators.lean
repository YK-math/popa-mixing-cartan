module

public import Mathlib
public import PopaMixing.Defs

@[expose] public section

/-! Multiplication and composition operators on `L²`, and generated von Neumann algebras. -/
open MeasureTheory Set Filter Topology ComplexConjugate
open scoped ENNReal
namespace PopaMixing

/-! ### Generated von Neumann algebras -/
section vN
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma mulA (A B : H →L[ℂ] H) (F : H) : (A * B) F = A (B F) := rfl
lemma addA (A B : H →L[ℂ] H) (F : H) : (A + B) F = A F + B F := rfl
lemma smulA (c : ℂ) (B : H →L[ℂ] H) (F : H) : (c • B) F = c • B F := rfl
lemma oneA (F : H) : (1 : H →L[ℂ] H) F = F := rfl

/-- `z` commutes with `s` and `s*` for every `s ∈ S`. -/
def Comm (S : Set (H →L[ℂ] H)) (z : H →L[ℂ] H) : Prop := ∀ s ∈ S, s * z = z * s ∧ star s * z = z * star s

lemma mem_vN {S : Set (H →L[ℂ] H)} {y : H →L[ℂ] H} : y ∈ vN S ↔ ∀ z, Comm S z → z * y = y * z := by
  have h1 : ∀ z, z ∈ StarSubalgebra.centralizer ℂ S ↔ Comm S z := fun z => StarSubalgebra.mem_centralizer_iff ℂ
  change y ∈ StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H)) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h z hz; exact (h z ((h1 z).2 hz)).1
  · intro h z hz
    exact ⟨h z ((h1 z).1 hz), h _ ((h1 _).1 (star_mem hz))⟩

lemma Comm.star {S : Set (H →L[ℂ] H)} {z : H →L[ℂ] H} (h : Comm S z) : Comm S (star z) := by
  intro s hs
  have h1 := congrArg Star.star (h s hs).1
  have h2 := congrArg Star.star (h s hs).2
  simp only [star_mul, star_star] at h1 h2
  exact ⟨h2.symm, h1.symm⟩

lemma subset_vN {S : Set (H →L[ℂ] H)} {y} (h : y ∈ S) : y ∈ vN S := mem_vN.2 fun _ hz => (hz y h).1.symm

lemma vN_mono {S T : Set (H →L[ℂ] H)} (h : ∀ s ∈ S, s ∈ vN T) {y} (hy : y ∈ vN S) : y ∈ vN T := by
  refine mem_vN.2 fun z hz => mem_vN.1 hy z fun s hs => ⟨(mem_vN.1 (h s hs) z hz).symm, ?_⟩
  exact (mem_vN.1 (star_mem (h s hs)) z hz).symm

lemma smul_mem_vN {S : Set (H →L[ℂ] H)} (c : ℂ) {y} (h : y ∈ vN S) : c • y ∈ vN S :=
  mem_vN.2 fun z hz => by rw [mul_smul_comm, smul_mul_assoc, mem_vN.1 h z hz]

/-- Strong limits of sequences stay in a von Neumann algebra. -/
lemma lim_mem_vN {S : Set (H →L[ℂ] H)} {T : ℕ → H →L[ℂ] H} {V : H →L[ℂ] H} (h : ∀ n, T n ∈ vN S)
    (hl : ∀ F, Tendsto (fun n => T n F) atTop (𝓝 (V F))) : V ∈ vN S := by
  refine mem_vN.2 fun z hz => ContinuousLinearMap.ext fun F => ?_
  refine tendsto_nhds_unique ((z.continuous.tendsto _).comp (hl F)) ?_
  refine (hl (z F)).congr fun n => ?_
  exact (congrArg (fun A : H →L[ℂ] H => A F) (mem_vN.1 (h n) z hz)).symm

/-! ### Strong limits -/

lemma dense_ext {D : Set H} (hD : closure (Submodule.span ℂ D : Set H) = univ) {A B : H →L[ℂ] H}
    (h : ∀ F ∈ D, A F = B F) : A = B := by
  refine ContinuousLinearMap.ext_on (s := D) ?_ h
  exact dense_iff_closure_eq.2 hD

lemma dense_tendsto {D : Set H} (hD : closure (Submodule.span ℂ D : Set H) = univ) {T : ℕ → H →L[ℂ] H}
    {C : ℝ} (hC : ∀ n F, ‖T n F‖ ≤ C * ‖F‖) (h : ∀ F ∈ D, Tendsto (fun n => T n F) atTop (𝓝 0)) (F : H) :
    Tendsto (fun n => T n F) atTop (𝓝 0) := by
  have h1 : ∀ F ∈ Submodule.span ℂ D, Tendsto (fun n => T n F) atTop (𝓝 0) := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => simpa using hx.add hy
    | smul c x _ hx => simpa using hx.const_smul c
  have hC0 : 0 ≤ |C| := abs_nonneg C
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hF : F ∈ closure (Submodule.span ℂ D : Set H) := by rw [hD]; trivial
  obtain ⟨G, hG, hd⟩ := Metric.mem_closure_iff.1 hF (ε / (2 * (|C| + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h1 G hG) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  rw [dist_zero_right] at h2 ⊢
  have h3 : T n F = T n (F - G) + T n G := by rw [← map_add]; simp
  have h4 : ‖T n (F - G)‖ ≤ ε / 2 := by
    refine (hC n _).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans ?_)
    rw [dist_eq_norm] at hd
    calc |C| * ‖F - G‖ ≤ (|C| + 1) * (ε / (2 * (|C| + 1))) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  rw [h3]; exact (norm_add_le _ _).trans_lt (by linarith)

lemma dense_cauchy {D : Set H} (hD : closure (Submodule.span ℂ D : Set H) = univ) {T : ℕ → H →L[ℂ] H}
    (hC : ∀ n F, ‖T n F‖ = ‖F‖) (h : ∀ F ∈ D, CauchySeq (fun n => T n F)) :
    ∃ V : H →L[ℂ] H, ∀ F, Tendsto (fun n => T n F) atTop (𝓝 (V F)) := by
  have h1 : ∀ F ∈ Submodule.span ℂ D, CauchySeq (fun n => T n F) := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simpa using cauchySeq_const (0 : H)
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hx
      obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hy
      simpa using (ha.add hb).cauchySeq
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hx
      simpa using (ha.const_smul c).cauchySeq
  have h2 : ∀ F, ∃ l, Tendsto (fun n => T n F) atTop (𝓝 l) := by
    intro F
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    have hF : F ∈ closure (Submodule.span ℂ D : Set H) := by rw [hD]; trivial
    obtain ⟨G, hG, hd⟩ := Metric.mem_closure_iff.1 hF (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (h1 G hG) (ε / 4) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h3 : ∀ k, dist (T k F) (T k G) < ε / 4 := fun k => by
      rw [dist_eq_norm, ← map_sub, hC, ← dist_eq_norm]; exact hd
    have h4 := dist_triangle4 (T n F) (T n G) (T N G) (T N F)
    have h5 := h3 N
    rw [dist_comm] at h5
    linarith [h3 n, hN n hn]
  choose f hf using h2
  exact ⟨continuousLinearMapOfTendsto T (tendsto_pi_nhds.2 hf), hf⟩

end vN

/-! ### Operators on `L²` -/
section L2
variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y}

noncomputable abbrev HH (m : Measure Y) := Lp ℂ 2 m

/-- Bounded measurable functions. -/
def Bdd (f : Y → ℂ) : Prop := Measurable f ∧ ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C

lemma Bdd.mul {f g : Y → ℂ} (hf : Bdd f) (hg : Bdd g) : Bdd fun y => f y * g y := by
  obtain ⟨hf, C, hC⟩ := hf; obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.mul hg, |C| * |D|, fun y => ?_⟩
  rw [norm_mul]
  exact mul_le_mul ((hC y).trans (le_abs_self _)) ((hD y).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
lemma Bdd.conj {f : Y → ℂ} (hf : Bdd f) : Bdd fun y => conj (f y) :=
  ⟨Complex.continuous_conj.measurable.comp hf.1, hf.2.imp fun C h y => by simpa using h y⟩
lemma Bdd.const (c : ℂ) : Bdd fun _ : Y => c := ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩
lemma Bdd.comp {Z : Type*} [MeasurableSpace Z] {f : Y → ℂ} (hf : Bdd f) {φ : Z → Y} (hφ : Measurable φ) :
    Bdd fun z => f (φ z) := ⟨hf.1.comp hφ, hf.2.imp fun C h z => h _⟩
lemma Bdd.add {f g : Y → ℂ} (hf : Bdd f) (hg : Bdd g) : Bdd fun y => f y + g y := by
  obtain ⟨hf, C, hC⟩ := hf; obtain ⟨hg, D, hD⟩ := hg
  exact ⟨hf.add hg, C + D, fun y => (norm_add_le _ _).trans (add_le_add (hC y) (hD y))⟩
lemma Bdd.ind {B : Set Y} (hB : MeasurableSet B) : Bdd (B.indicator fun _ => (1 : ℂ)) :=
  ⟨measurable_const.indicator hB, 1, fun y => by by_cases h : y ∈ B <;> simp [h]⟩

lemma memLp_mul {f : Y → ℂ} (hf : Bdd f) (F : HH m) : MemLp (fun y => f y * F y) 2 m := by
  obtain ⟨hf, C, hC⟩ := hf
  exact (Lp.memLp F).of_le_mul (hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F))
    (Eventually.of_forall fun y => by rw [norm_mul]; gcongr; exact hC y)

open Classical in
/-- Multiplication by a bounded measurable function (and zero for other functions). -/
noncomputable def mulOp (m : Measure Y) (f : Y → ℂ) : HH m →L[ℂ] HH m :=
  if hf : Bdd f then LinearMap.mkContinuous
    { toFun := fun F => (memLp_mul hf F).toLp
      map_add' := fun F G => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul hf (F + G)).coeFn_toLp, (memLp_mul hf F).coeFn_toLp,
          (memLp_mul hf G).coeFn_toLp, Lp.coeFn_add F G,
          Lp.coeFn_add (memLp_mul hf F).toLp (memLp_mul hf G).toLp] with y h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c F => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul hf (c • F)).coeFn_toLp, (memLp_mul hf F).coeFn_toLp,
          Lp.coeFn_smul c F, Lp.coeFn_smul c (memLp_mul hf F).toLp] with y h1 h2 h3 h4
        rw [h1, h3, RingHom.id_apply, h4, Pi.smul_apply, Pi.smul_apply, h2, smul_eq_mul, smul_eq_mul]; ring }
    hf.2.choose fun F => Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [(memLp_mul hf F).coeFn_toLp] with y h
      change ‖((memLp_mul hf F).toLp _ : HH m) y‖ ≤ _
      rw [h, norm_mul]; gcongr; exact hf.2.choose_spec y)
  else 0

lemma coe_mulOp {f : Y → ℂ} (hf : Bdd f) (F : HH m) : mulOp m f F =ᵐ[m] fun y => f y * F y := by
  rw [mulOp, dif_pos hf]; exact (memLp_mul hf F).coeFn_toLp

lemma norm_mulOp_le {f : Y → ℂ} (hf : Bdd f) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) (F : HH m) :
    ‖mulOp m f F‖ ≤ C * ‖F‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coe_mulOp hf F] with y h
  rw [h, norm_mul]; gcongr; exact hC y

lemma mulOp_mul {f g : Y → ℂ} (hf : Bdd f) (hg : Bdd g) : mulOp m f * mulOp m g = mulOp m fun y => f y * g y := by
  ext1 F; refine Lp.ext ?_
  filter_upwards [coe_mulOp hf (mulOp m g F), coe_mulOp hg F, coe_mulOp (hf.mul hg) F] with y h1 h2 h3
  rw [mulA, h1, h2, h3, mul_assoc]

lemma mulOp_comm {f g : Y → ℂ} (hf : Bdd f) (hg : Bdd g) : mulOp m f * mulOp m g = mulOp m g * mulOp m f := by
  rw [mulOp_mul hf hg, mulOp_mul hg hf]; congr 1; ext y; ring

lemma mulOp_add {f g : Y → ℂ} (hf : Bdd f) (hg : Bdd g) : mulOp m f + mulOp m g = mulOp m fun y => f y + g y := by
  ext1 F; refine Lp.ext ?_
  filter_upwards [coe_mulOp hf F, coe_mulOp hg F, coe_mulOp (hf.add hg) F, Lp.coeFn_add (mulOp m f F) (mulOp m g F)]
    with y h1 h2 h3 h4
  rw [addA, h4, Pi.add_apply, h1, h2, h3, add_mul]

lemma mulOp_const (c : ℂ) : mulOp m (fun _ => c) = c • 1 := by
  ext1 F; refine Lp.ext ?_
  filter_upwards [coe_mulOp (.const c) F, Lp.coeFn_smul c F] with y h1 h2
  rw [h1, smulA, oneA, h2]; rfl

lemma star_mulOp {f : Y → ℂ} (hf : Bdd f) : star (mulOp m f) = mulOp m fun y => conj (f y) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro F G
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coe_mulOp hf G, coe_mulOp hf.conj F] with y h1 h2
  rw [h1, h2]; simp only [RCLike.inner_apply, map_mul, Complex.conj_conj]; ring

/-- Composition with a measure preserving map. -/
noncomputable def cmp (φ : Y → Y) (hφ : MeasurePreserving φ m m) : HH m →L[ℂ] HH m :=
  (Lp.compMeasurePreservingₗᵢ ℂ φ hφ).toContinuousLinearMap

lemma coe_cmp {φ : Y → Y} (hφ : MeasurePreserving φ m m) (F : HH m) : cmp φ hφ F =ᵐ[m] fun y => F (φ y) :=
  Lp.coeFn_compMeasurePreserving F hφ

lemma norm_cmp {φ : Y → Y} (hφ : MeasurePreserving φ m m) (F : HH m) : ‖cmp φ hφ F‖ = ‖F‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ φ hφ).norm_map F

lemma cmp_mul {φ ψ : Y → Y} (hφ : MeasurePreserving φ m m) (hψ : MeasurePreserving ψ m m) :
    cmp φ hφ * cmp ψ hψ = cmp (ψ ∘ φ) (hψ.comp hφ) := by
  ext1 F; refine Lp.ext ?_
  filter_upwards [coe_cmp hφ (cmp ψ hψ F), hφ.quasiMeasurePreserving.ae (coe_cmp hψ F), coe_cmp (hψ.comp hφ) F]
    with y h1 h2 h3
  rw [mulA, h1, h2, h3]; rfl

lemma cmp_congr {φ ψ : Y → Y} (hφ : MeasurePreserving φ m m) (hψ : MeasurePreserving ψ m m)
    (h : φ = ψ) : cmp φ hφ = cmp ψ hψ := by subst h; rfl

lemma cmp_id : cmp (m := m) id (MeasurePreserving.id m) = 1 := by
  ext1 F; exact Lp.compMeasurePreserving_id_apply F

lemma cmp_mulOp {φ : Y → Y} (hφ : MeasurePreserving φ m m) {f : Y → ℂ} (hf : Bdd f) :
    cmp φ hφ * mulOp m f = mulOp m (fun y => f (φ y)) * cmp φ hφ := by
  ext1 F; refine Lp.ext ?_
  filter_upwards [coe_cmp hφ (mulOp m f F), hφ.quasiMeasurePreserving.ae (coe_mulOp hf F), coe_cmp hφ F,
    coe_mulOp (hf.comp hφ.measurable) (cmp φ hφ F)] with y h1 h2 h3 h4
  rw [mulA, mulA, h1, h2, h4, h3]

lemma star_cmp {φ ψ : Y → Y} (hφ : MeasurePreserving φ m m) (hψ : MeasurePreserving ψ m m)
    (h : ψ ∘ φ = id) (h' : φ ∘ ψ = id) : star (cmp φ hφ) = cmp ψ hψ := by
  have h1 : star (cmp φ hφ) * cmp φ hφ = 1 := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
    exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 (norm_cmp hφ)
  have h2 : cmp φ hφ * cmp ψ hψ = 1 := by
    rw [cmp_mul, ← cmp_id]; exact cmp_congr _ _ h
  calc star (cmp φ hφ) = star (cmp φ hφ) * (cmp φ hφ * cmp ψ hψ) := by rw [h2, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

end L2
end PopaMixing
