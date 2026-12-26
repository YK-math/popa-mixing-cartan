module

public import Mathlib
public import PopaMixing.Operators

@[expose] public section

/-! The abstract conjugation argument: infinite products of commuting unitaries `w_n w'_n` with `w_n` in the
algebra and `w'_n` in its commutant. -/
open Set Filter Topology
namespace PopaMixing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma isom_of {A : H →L[ℂ] H} (h : star A * A = 1) (F : H) : ‖A F‖ = ‖F‖ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] at h
  exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self A).2 h F

lemma tendsto_app {A : ℕ → H →L[ℂ] H} {B : H →L[ℂ] H} {x : ℕ → H} {y : H} (hA : ∀ n F, ‖A n F‖ = ‖F‖)
    (h : ∀ F, Tendsto (fun n => A n F) atTop (𝓝 (B F))) (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => A n (x n)) atTop (𝓝 (B y)) := by
  have h1 : Tendsto (fun n => A n (x n - y)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [hA]
    exact tendsto_iff_norm_sub_tendsto_zero.1 hx
  have h2 := h1.add (h y)
  rw [zero_add] at h2
  refine h2.congr fun n => ?_
  rw [← map_add]; simp

lemma UConj.refl (M C : VonNeumannAlgebra H) : UConj M C C := ⟨1, one_mem _, by simp, by simp, by simp⟩
lemma UConj.symm {M C D : VonNeumannAlgebra H} (h : UConj M C D) : UConj M D C := by
  obtain ⟨u, hu, h1, h2, h3⟩ := h
  refine ⟨star u, star_mem hu, by simpa using h2, by simpa using h1, fun y => ?_⟩
  rw [h3, star_star]
  have : u * (star u * y * u) * star u = (u * star u) * y * (u * star u) := by simp only [mul_assoc]
  rw [this, h1, one_mul, mul_one]
lemma UConj.trans {M C D E : VonNeumannAlgebra H} (h : UConj M C D) (h' : UConj M D E) : UConj M C E := by
  obtain ⟨u, hu, h1, h2, h3⟩ := h
  obtain ⟨w, hw, g1, g2, g3⟩ := h'
  refine ⟨w * u, mul_mem hw hu, ?_, ?_, fun y => ?_⟩
  · rw [star_mul]; calc _ = w * (u * star u) * star w := by simp only [mul_assoc]
      _ = _ := by rw [h1, mul_one, g1]
  · rw [star_mul]; calc _ = star u * (star w * w) * u := by simp only [mul_assoc]
      _ = _ := by rw [g2, mul_one, h2]
  · rw [h3, g3, star_mul]; simp only [mul_assoc]

/-- The data for the conjugation argument. -/
structure Sys (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  S : Set (H →L[ℂ] H)
  A : VonNeumannAlgebra H
  D : Set H
  ξ : H
  hξ : ‖ξ‖ = 1
  hD : closure (Submodule.span ℂ D : Set H) = univ
  hDξ : ∀ F ∈ D, ∃ c, Comm S c ∧ F = c ξ
  hA : ∀ a ∈ A, a ∈ vN S
  hab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a
  v : ℕ → H →L[ℂ] H
  v' : ℕ → H →L[ℂ] H
  d : ℕ → H →L[ℂ] H
  d' : ℕ → H →L[ℂ] H
  v_star : ∀ n, star (v n) = v n
  v_sq : ∀ n, v n * v n = 1
  v'_star : ∀ n, star (v' n) = v' n
  v'_sq : ∀ n, v' n * v' n = 1
  d_star : ∀ n, star (d n) = d n
  d_sq : ∀ n, d n * d n = 1
  d'_le : ∀ n F, ‖d' n F‖ ≤ ‖F‖
  v_mem : ∀ n, v n ∈ vN S
  v'_c : ∀ n, Comm S (v' n)
  d_mem : ∀ n, d n ∈ A
  d'_c : ∀ n, Comm S (d' n)
  vv : ∀ n m, v n * v m = v m * v n
  v'v' : ∀ n m, v' n * v' m = v' m * v' n
  dv_ne : ∀ n m, m ≠ n → d n * v m = v m * d n
  dv : ∀ n, d n * v n = -(v n * d n)
  v_xi : ∀ n, v n ξ = v' n ξ
  d_xi : ∀ n, d n ξ = d' n ξ
  hsum : ∀ F ∈ D, Summable fun n => ‖v n F - v' n F‖
  hlim : ∀ F ∈ D, Tendsto (fun n => d n F - d' n F) atTop (𝓝 0)

namespace Sys
variable (s : Sys H)

noncomputable def c0 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
lemma c0_sq : c0 * c0 = 1 / 2 := by
  have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  unfold c0; rw [← Complex.ofReal_mul, this]; norm_num
lemma c0_star : star c0 = c0 := Complex.conj_ofReal _

noncomputable def w (n : ℕ) : H →L[ℂ] H := c0 • (1 + Complex.I • s.v n)
noncomputable def w' (n : ℕ) : H →L[ℂ] H := c0 • (1 - Complex.I • s.v' n)
noncomputable def Q (n : ℕ) : H →L[ℂ] H := s.w n * s.w' n

lemma w_star (n) : star (s.w n) = c0 • (1 - Complex.I • s.v n) := by
  simp only [w, star_smul, star_add, star_one, s.v_star, c0_star]
  rw [show star Complex.I = -Complex.I from Complex.conj_I, neg_smul, sub_eq_add_neg]
lemma w'_star (n) : star (s.w' n) = c0 • (1 + Complex.I • s.v' n) := by
  simp only [w', star_smul, star_sub, star_one, s.v'_star, c0_star]
  rw [show star Complex.I = -Complex.I from Complex.conj_I, neg_smul, sub_neg_eq_add]

lemma unit_aux {x : H →L[ℂ] H} (hx : x * x = 1) :
    (c0 • (1 - Complex.I • x)) * (c0 • (1 + Complex.I • x)) = 1 ∧
    (c0 • (1 + Complex.I • x)) * (c0 • (1 - Complex.I • x)) = 1 := by
  have h2 : (Complex.I * Complex.I) = -1 := Complex.I_mul_I
  constructor
  · simp only [smul_mul_smul_comm, c0_sq, sub_mul, mul_add, one_mul, mul_one, hx, h2]
    module
  · simp only [smul_mul_smul_comm, c0_sq, add_mul, mul_sub, one_mul, mul_one, hx, h2]
    module

lemma w_u1 (n) : star (s.w n) * s.w n = 1 := by rw [w_star, w]; exact (unit_aux (s.v_sq n)).1
lemma w_u2 (n) : s.w n * star (s.w n) = 1 := by rw [w_star, w]; exact (unit_aux (s.v_sq n)).2
lemma w'_u1 (n) : star (s.w' n) * s.w' n = 1 := by rw [w'_star, w']; exact (unit_aux (s.v'_sq n)).2
lemma w'_u2 (n) : s.w' n * star (s.w' n) = 1 := by rw [w'_star, w']; exact (unit_aux (s.v'_sq n)).1

lemma w_mem (n) : s.w n ∈ vN s.S := smul_mem_vN _ (add_mem (one_mem _) (smul_mem_vN _ (s.v_mem n)))
lemma comm_lin {S : Set (H →L[ℂ] H)} {z : H →L[ℂ] H} (hz : Comm S z) (a b : ℂ) : Comm S (a • 1 + b • z) := by
  intro t ht
  constructor
  · rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, (hz t ht).1, mul_one, one_mul]
  · rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, (hz t ht).2, mul_one, one_mul]
lemma w'_c (n) : Comm s.S (s.w' n) := by
  have : s.w' n = c0 • 1 + (-(c0 * Complex.I)) • s.v' n := by rw [w']; module
  rw [this]; exact comm_lin (s.v'_c n) _ _

lemma ww (n m) : s.w n * s.w m = s.w m * s.w n := by
  simp only [w, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, s.vv n m]; congr 1; abel
lemma w'w' (n m) : s.w' n * s.w' m = s.w' m * s.w' n := by
  simp only [w', smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, s.v'v' n m]; congr 1; abel
lemma w'w (n m) : s.w' n * s.w m = s.w m * s.w' n := mem_vN.1 (s.w_mem m) _ (s.w'_c n)
lemma QQ (n m) : s.Q n * s.Q m = s.Q m * s.Q n := by
  unfold Q
  calc _ = s.w n * (s.w' n * s.w m) * s.w' m := by simp only [mul_assoc]
    _ = (s.w n * s.w m) * (s.w' n * s.w' m) := by rw [w'w]; simp only [mul_assoc]
    _ = s.w m * (s.w n * s.w' m) * s.w' n := by rw [ww, w'w']; simp only [mul_assoc]
    _ = _ := by rw [← w'w]; simp only [mul_assoc]
lemma Q_u1 (n) : star (s.Q n) * s.Q n = 1 := by
  unfold Q; rw [star_mul]
  calc _ = star (s.w' n) * (star (s.w n) * s.w n) * s.w' n := by simp only [mul_assoc]
    _ = _ := by rw [w_u1, mul_one, w'_u1]
lemma Q_u2 (n) : s.Q n * star (s.Q n) = 1 := by
  unfold Q; rw [star_mul]
  calc _ = s.w n * (s.w' n * star (s.w' n)) * star (s.w n) := by simp only [mul_assoc]
    _ = _ := by rw [w'_u2, mul_one, w_u2]

lemma Q_sub (n) (F : H) : ‖s.Q n F - F‖ ≤ ‖s.v n F - s.v' n F‖ := by
  have hc : s.v' n * s.v n = s.v n * s.v' n := mem_vN.1 (s.v_mem n) _ (s.v'_c n)
  have h1 : s.Q n - 1 = (1 / 2 : ℂ) • (s.v' n * (s.v n - s.v' n)) + (Complex.I / 2) • (s.v n - s.v' n) := by
    have h2 : (Complex.I * Complex.I) = -1 := Complex.I_mul_I
    unfold Q w w'
    simp only [smul_mul_smul_comm, c0_sq, add_mul, mul_sub, one_mul, mul_one, s.v'_sq, h2, hc]
    module
  have h3 : s.Q n F - F = (1 / 2 : ℂ) • s.v' n (s.v n F - s.v' n F) + (Complex.I / 2) • (s.v n F - s.v' n F) := by
    have := congrArg (fun T : H →L[ℂ] H => T F) h1
    exact this
  rw [h3]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, isom_of (by rw [s.v'_star, s.v'_sq])]
  simp; ring

/-- Partial products. -/
noncomputable def P (I : Set ℕ) (a : ℕ → H →L[ℂ] H) : ℕ → H →L[ℂ] H
  | 0 => 1
  | N + 1 => P I a N * (open Classical in if N ∈ I then a N else 1)

section P
variable {I : Set ℕ} {a : ℕ → H →L[ℂ] H}

lemma P_succ_mem {N} (h : N ∈ I) : P I a (N + 1) = P I a N * a N := by simp [P, h]
lemma P_succ_not {N} (h : N ∉ I) : P I a (N + 1) = P I a N := by simp [P, h]

lemma P_comm {z : H →L[ℂ] H} (N) (h : ∀ n < N, n ∈ I → a n * z = z * a n) : P I a N * z = z * P I a N := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    have ih := ih fun n hn => h n (by omega)
    by_cases hN : N ∈ I
    · rw [P_succ_mem hN, mul_assoc, h N (by omega) hN, ← mul_assoc, ih, mul_assoc]
    · rw [P_succ_not hN, ih]

lemma P_u1 (h : ∀ n, star (a n) * a n = 1) (N) : star (P I a N) * P I a N = 1 := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    by_cases hN : N ∈ I
    · rw [P_succ_mem hN, star_mul]
      calc _ = star (a N) * (star (P I a N) * P I a N) * a N := by simp only [mul_assoc]
        _ = _ := by rw [ih, mul_one, h]
    · rw [P_succ_not hN, ih]
lemma P_u2 (h : ∀ n, a n * star (a n) = 1) (N) : P I a N * star (P I a N) = 1 := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    by_cases hN : N ∈ I
    · rw [P_succ_mem hN, star_mul]
      calc _ = P I a N * (a N * star (a N)) * star (P I a N) := by simp only [mul_assoc]
        _ = _ := by rw [h, mul_one, ih]
    · rw [P_succ_not hN, ih]
end P

lemma P_Q (I) (N) : P I s.Q N = P I s.w N * P I s.w' N := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    by_cases hN : N ∈ I
    · rw [P_succ_mem hN, P_succ_mem hN, P_succ_mem hN, ih, Q]
      have := P_comm (I := I) (a := s.w') (z := s.w N) N fun n _ _ => s.w'w n N
      calc _ = P I s.w N * (P I s.w' N * s.w N) * s.w' N := by simp only [mul_assoc]
        _ = _ := by rw [this]; simp only [mul_assoc]
    · rw [P_succ_not hN, P_succ_not hN, P_succ_not hN, ih]

lemma Pw_mem (I) (N) : P I s.w N ∈ vN s.S := by
  induction N with
  | zero => exact one_mem _
  | succ N ih =>
    by_cases hN : N ∈ I
    · rw [P_succ_mem hN]; exact mul_mem ih (s.w_mem N)
    · rwa [P_succ_not hN]
lemma Pw'_c (I) (N) {y} (hy : y ∈ vN s.S) : P I s.w' N * y = y * P I s.w' N :=
  P_comm N fun n _ _ => mem_vN.1 hy _ (s.w'_c n)

lemma cauchyP (I) : ∀ F ∈ s.D, CauchySeq fun N => P I s.Q N F := by
  intro F hF
  refine cauchySeq_of_dist_le_of_summable _ (fun n => ?_) (s.hsum F hF)
  by_cases hN : n ∈ I
  · rw [P_succ_mem hN, dist_comm, dist_eq_norm, mulA, ← map_sub, isom_of (P_u1 s.Q_u1 n)]
    exact s.Q_sub n F
  · rw [P_succ_not hN, dist_self]; exact norm_nonneg _
lemma cauchyPs (I) : ∀ F ∈ s.D, CauchySeq fun N => star (P I s.Q N) F := by
  intro F hF
  refine cauchySeq_of_dist_le_of_summable _ (fun n => ?_) (s.hsum F hF)
  by_cases hN : n ∈ I
  · have hc : P I s.Q (n + 1) = s.Q n * P I s.Q n := by
      rw [P_succ_mem hN]; exact P_comm n fun k _ _ => s.QQ k n
    have hu : star (star (P I s.Q n)) * star (P I s.Q n) = 1 := by rw [star_star]; exact P_u2 s.Q_u2 n
    have hu' : star (star (s.Q n)) * star (s.Q n) = 1 := by rw [star_star]; exact s.Q_u2 n
    rw [hc, star_mul, dist_eq_norm, mulA, ← map_sub, isom_of hu]
    have : F - star (s.Q n) F = star (s.Q n) (s.Q n F - F) := by
      rw [map_sub, ← mulA, s.Q_u1]; rfl
    rw [this, isom_of hu']
    exact s.Q_sub n F
  · rw [P_succ_not hN, dist_self]; exact norm_nonneg _

lemma exists_V (I : Set ℕ) : ∃ V : H →L[ℂ] H, star V * V = 1 ∧ V * star V = 1 ∧
    (∀ F, Tendsto (fun N => P I s.Q N F) atTop (𝓝 (V F))) ∧
    ∀ F, Tendsto (fun N => star (P I s.Q N) F) atTop (𝓝 (star V F)) := by
  have hu : ∀ N F, ‖P I s.Q N F‖ = ‖F‖ := fun N => isom_of (P_u1 s.Q_u1 N)
  have hu' : ∀ N F, ‖star (P I s.Q N) F‖ = ‖F‖ := fun N => isom_of (by rw [star_star]; exact P_u2 s.Q_u2 N)
  obtain ⟨V, hV⟩ := dense_cauchy s.hD hu (s.cauchyP I)
  obtain ⟨U, hU⟩ := dense_cauchy s.hD hu' (s.cauchyPs I)
  have h1 : V * U = 1 := by
    ext1 F
    have hq := tendsto_app hu hV (hU F)
    change V (U F) = F
    refine tendsto_nhds_unique hq (tendsto_const_nhds.congr fun N => ?_)
    rw [← mulA, P_u2 s.Q_u2]; rfl
  have h3 : star V * V = 1 := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
    refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self V).1 fun F => ?_
    exact tendsto_nhds_unique (hV F).norm (by simp only [hu]; exact tendsto_const_nhds)
  have h4 : star V = U := by
    calc star V = star V * (V * U) := by rw [h1, mul_one]
      _ = _ := by rw [← mul_assoc, h3, one_mul]
  exact ⟨V, h3, by rw [h4, h1], hV, by rw [h4]; exact hU⟩

noncomputable def V (I : Set ℕ) : H →L[ℂ] H := (s.exists_V I).choose
lemma V_u1 (I) : star (s.V I) * s.V I = 1 := (s.exists_V I).choose_spec.1
lemma V_u2 (I) : s.V I * star (s.V I) = 1 := (s.exists_V I).choose_spec.2.1
lemma V_lim (I) (F) : Tendsto (fun N => P I s.Q N F) atTop (𝓝 (s.V I F)) := (s.exists_V I).choose_spec.2.2.1 F
lemma V_lim' (I) (F) : Tendsto (fun N => star (P I s.Q N) F) atTop (𝓝 (star (s.V I) F)) :=
  (s.exists_V I).choose_spec.2.2.2 F

lemma V_empty : s.V ∅ = 1 := by
  ext1 F
  refine tendsto_nhds_unique (s.V_lim ∅ F) (tendsto_const_nhds.congr fun N => ?_)
  have : P ∅ s.Q N = 1 := by
    induction N with
    | zero => rfl
    | succ N ih => rw [P_succ_not (by simp), ih]
  rw [this]

/-- Conjugation by `V_I` on `M` is a strong limit of inner automorphisms. -/
lemma approx_inner (I) {y} (hy : y ∈ vN s.S) (F) :
    Tendsto (fun N => (P I s.w N * y * star (P I s.w N)) F) atTop (𝓝 ((s.V I * y * star (s.V I)) F)) := by
  have hu : ∀ N F, ‖P I s.Q N F‖ = ‖F‖ := fun N => isom_of (P_u1 s.Q_u1 N)
  refine (tendsto_app hu (s.V_lim I) ((y.continuous.tendsto _).comp (s.V_lim' I F))).congr fun N => ?_
  have : P I s.w N * y * star (P I s.w N) = P I s.Q N * y * star (P I s.Q N) := by
    have h1 := s.Pw'_c I N hy
    rw [P_Q, star_mul]
    calc _ = P I s.w N * y * (P I s.w' N * star (P I s.w' N)) * star (P I s.w N) := by rw [P_u2 s.w'_u2, mul_one]
      _ = P I s.w N * (y * P I s.w' N) * star (P I s.w' N) * star (P I s.w N) := by simp only [mul_assoc]
      _ = _ := by rw [← h1]; simp only [mul_assoc]
  rw [this]; rfl

lemma V_mem (I) {y} (hy : y ∈ vN s.S) : s.V I * y * star (s.V I) ∈ vN s.S :=
  lim_mem_vN (fun N => mul_mem (mul_mem (s.Pw_mem I N) hy) (star_mem (s.Pw_mem I N))) (s.approx_inner I hy)
lemma V_mem' (I) {y} (hy : y ∈ vN s.S) : star (s.V I) * y * s.V I ∈ vN s.S := by
  have hu : ∀ N F, ‖star (P I s.Q N) F‖ = ‖F‖ := fun N => isom_of (by rw [star_star]; exact P_u2 s.Q_u2 N)
  refine lim_mem_vN (T := fun N => star (P I s.w N) * y * P I s.w N)
    (fun N => mul_mem (mul_mem (star_mem (s.Pw_mem I N)) hy) (s.Pw_mem I N)) fun F => ?_
  refine (tendsto_app hu (s.V_lim' I) ((y.continuous.tendsto _).comp (s.V_lim I F))).congr fun N => ?_
  have : star (P I s.w N) * y * P I s.w N = star (P I s.Q N) * y * P I s.Q N := by
    have h1 := s.Pw'_c I N (mul_mem (mul_mem (star_mem (s.Pw_mem I N)) hy) (s.Pw_mem I N))
    rw [P_Q, star_mul]
    calc _ = star (P I s.w' N) * P I s.w' N * (star (P I s.w N) * y * P I s.w N) := by rw [P_u1 s.w'_u1, one_mul]
      _ = star (P I s.w' N) * (P I s.w' N * (star (P I s.w N) * y * P I s.w N)) := by simp only [mul_assoc]
      _ = _ := by rw [h1]; simp only [mul_assoc]
  rw [this]; rfl

/-- Conjugate of a von Neumann algebra by an operator. -/
noncomputable def cj (V : H →L[ℂ] H) (A : VonNeumannAlgebra H) : VonNeumannAlgebra H :=
  vN {T | ∃ a ∈ A, T = V * a * star V}

lemma mem_cj {V : H →L[ℂ] H} (h1 : star V * V = 1) (h2 : V * star V = 1) {A : VonNeumannAlgebra H} {y} :
    y ∈ cj V A ↔ star V * y * V ∈ A := by
  have e : ∀ y, V * (star V * y * V) * star V = y := fun y => by
    calc _ = (V * star V) * y * (V * star V) := by simp only [mul_assoc]
      _ = _ := by rw [h2, one_mul, mul_one]
  constructor
  · intro hy
    rw [← VonNeumannAlgebra.commutant_commutant A, VonNeumannAlgebra.mem_commutant_iff]
    intro z hz
    rw [VonNeumannAlgebra.mem_commutant_iff] at hz
    have hc : Comm {T | ∃ a ∈ A, T = V * a * star V} (V * z * star V) := by
      have : ∀ a ∈ A, (V * a * star V) * (V * z * star V) = (V * z * star V) * (V * a * star V) := by
        intro a ha
        calc _ = V * a * (star V * V) * z * star V := by simp only [mul_assoc]
          _ = V * (a * z) * star V := by rw [h1]; simp only [mul_assoc, one_mul]
          _ = V * z * (star V * V) * a * star V := by rw [hz a ha, h1]; simp only [mul_assoc, one_mul]
          _ = _ := by simp only [mul_assoc]
      rintro _ ⟨a, ha, rfl⟩
      refine ⟨this a ha, ?_⟩
      have h3 : star (V * a * star V) = V * star a * star V := by simp only [star_mul, star_star, mul_assoc]
      rw [h3]; exact this _ (star_mem ha)
    have h4 := mem_vN.1 hy _ hc
    calc z * (star V * y * V) = (star V * V) * z * (star V * y * V) := by rw [h1, one_mul]
      _ = star V * ((V * z * star V) * y) * V := by simp only [mul_assoc]
      _ = star V * y * V * z * (star V * V) := by rw [h4]; simp only [mul_assoc]
      _ = _ := by rw [h1, mul_one]
  · intro hy
    exact subset_vN ⟨_, hy, (e y).symm⟩

noncomputable def C (I : Set ℕ) : VonNeumannAlgebra H := cj (s.V I) s.A
lemma mem_C {I y} : y ∈ s.C I ↔ star (s.V I) * y * s.V I ∈ s.A := mem_cj (s.V_u1 I) (s.V_u2 I)
lemma V_conj (I y) : star (s.V I) * (s.V I * y * star (s.V I)) * s.V I = y := by
  calc _ = (star (s.V I) * s.V I) * y * (star (s.V I) * s.V I) := by simp only [mul_assoc]
    _ = _ := by rw [V_u1, one_mul, mul_one]
lemma V_conj' (I y) : s.V I * (star (s.V I) * y * s.V I) * star (s.V I) = y := by
  calc _ = (s.V I * star (s.V I)) * y * (s.V I * star (s.V I)) := by simp only [mul_assoc]
    _ = _ := by rw [V_u2, one_mul, mul_one]
lemma C_le {I y} (h : y ∈ s.C I) : y ∈ vN s.S := by
  have := s.V_mem I (s.hA _ (s.mem_C.1 h))
  rwa [V_conj'] at this
lemma C_empty : s.C ∅ = s.A := by
  ext y; rw [mem_C, V_empty]; simp

/-! ### Finite changes give conjugate subalgebras -/

lemma V_insert {J : Set ℕ} {n : ℕ} (hn : n ∉ J) : s.V (insert n J) = s.V J * s.Q n := by
  have h : ∀ N, P (insert n J) s.Q (n + 1 + N) = P J s.Q (n + 1 + N) * s.Q n := by
    have h0 : ∀ N ≤ n, P (insert n J) s.Q N = P J s.Q N := by
      intro N
      induction N with
      | zero => intro _; rfl
      | succ N ih =>
        intro hN
        have ih := ih (by omega)
        by_cases hJ : N ∈ J
        · rw [P_succ_mem hJ, P_succ_mem (mem_insert_of_mem _ hJ), ih]
        · rw [P_succ_not hJ, P_succ_not (by rintro (h | h); · omega
                                            · exact hJ h), ih]
    intro N
    induction N with
    | zero => rw [add_zero, P_succ_mem (mem_insert _ _), P_succ_not hn, h0 n le_rfl]
    | succ N ih =>
      rw [← add_assoc]
      by_cases hJ : n + 1 + N ∈ J
      · rw [P_succ_mem hJ, P_succ_mem (mem_insert_of_mem _ hJ), ih, mul_assoc, s.QQ, mul_assoc]
      · rw [P_succ_not hJ, P_succ_not (by rintro (h | h); · omega
                                          · exact hJ h), ih]
  ext1 F
  refine tendsto_nhds_unique ((s.V_lim (insert n J) F).comp (tendsto_add_atTop_nat (n + 1)))
    (((s.V_lim J (s.Q n F)).comp (tendsto_add_atTop_nat (n + 1))).congr fun N => ?_)
  simp only [Function.comp]
  rw [add_comm N, h]; rfl

lemma conj_insert {J : Set ℕ} {n : ℕ} (hn : n ∉ J) : UConj (vN s.S) (s.C J) (s.C (insert n J)) := by
  have hm := s.V_mem J (s.w_mem n)
  have hst : star (s.V J * s.w n * star (s.V J)) = s.V J * star (s.w n) * star (s.V J) := by
    simp only [star_mul, star_star, mul_assoc]
  have key : ∀ a b, (s.V J * a * star (s.V J)) * (s.V J * b * star (s.V J)) = s.V J * (a * b) * star (s.V J) := by
    intro a b
    calc _ = s.V J * a * (star (s.V J) * s.V J) * b * star (s.V J) := by simp only [mul_assoc]
      _ = _ := by rw [V_u1]; simp only [mul_assoc, one_mul]
  have u1 : (s.V J * s.w n * star (s.V J)) * star (s.V J * s.w n * star (s.V J)) = 1 := by
    rw [hst, key, w_u2, mul_one, V_u2]
  have u2 : star (s.V J * s.w n * star (s.V J)) * (s.V J * s.w n * star (s.V J)) = 1 := by
    rw [hst, key, w_u1, mul_one, V_u2]
  refine ⟨_, hm, u1, u2, fun y => ?_⟩
  have h1 : y ∈ vN s.S → star (s.V (insert n J)) *
      ((s.V J * s.w n * star (s.V J)) * y * star (s.V J * s.w n * star (s.V J))) * s.V (insert n J) =
      star (s.V J) * y * s.V J := by
    intro hy
    have h2 := mem_vN.1 (s.V_mem' J hy) _ (s.w'_c n)
    rw [s.V_insert hn, hst, star_mul, Q, star_mul]
    calc _ = star (s.w' n) * star (s.w n) * (star (s.V J) * s.V J) * s.w n * (star (s.V J) * y * s.V J) *
          star (s.w n) * (star (s.V J) * s.V J) * s.w n * s.w' n := by simp only [mul_assoc]
      _ = star (s.w' n) * (star (s.w n) * s.w n) * (star (s.V J) * y * s.V J) *
          (star (s.w n) * s.w n) * s.w' n := by rw [V_u1]; simp only [mul_assoc, one_mul]
      _ = star (s.w' n) * ((star (s.V J) * y * s.V J) * s.w' n) := by rw [w_u1]; simp only [mul_assoc, one_mul]
      _ = (star (s.w' n) * s.w' n) * (star (s.V J) * y * s.V J) := by rw [← h2]; simp only [mul_assoc]
      _ = _ := by rw [w'_u1, one_mul]
  constructor
  · intro hy
    rw [mem_C, h1 (s.C_le hy)]; exact s.mem_C.1 hy
  · intro hy
    have hy' : y ∈ vN s.S := by
      have := mul_mem (mul_mem (star_mem hm) (s.C_le hy)) hm
      convert this using 1
      calc y = (star (s.V J * s.w n * star (s.V J)) * (s.V J * s.w n * star (s.V J))) * y *
            (star (s.V J * s.w n * star (s.V J)) * (s.V J * s.w n * star (s.V J))) := by rw [u2, one_mul, mul_one]
        _ = _ := by simp only [mul_assoc]
    rw [mem_C, ← h1 hy']; exact s.mem_C.1 hy

lemma conj_finite {I J : Set ℕ} (h : (symmDiff I J).Finite) : UConj (vN s.S) (s.C I) (s.C J) := by
  have key : ∀ F : Finset ℕ, ∀ I : Set ℕ, UConj (vN s.S) (s.C I) (s.C (symmDiff I (F : Set ℕ))) := by
    classical
    intro F
    induction F using Finset.induction_on with
    | empty => intro I; rw [Finset.coe_empty, show symmDiff I (∅ : Set ℕ) = I from symmDiff_bot I]; exact UConj.refl _ _
    | insert n F hn ih =>
      intro I
      refine (ih I).trans ?_
      set K := symmDiff I (F : Set ℕ)
      by_cases hK : n ∈ K
      · have e : K = insert n (symmDiff I ((insert n F : Finset ℕ) : Set ℕ)) := by
          ext k; by_cases hk : k = n
          · subst hk; simp [hK]
          · simp [K, mem_symmDiff, hk]
        have hn' : n ∉ symmDiff I ((insert n F : Finset ℕ) : Set ℕ) := by
          simp only [K, mem_symmDiff, Finset.mem_coe, hn] at hK; simp [mem_symmDiff]; tauto
        have := (s.conj_insert hn').symm
        rwa [← e] at this
      · have e : symmDiff I ((insert n F : Finset ℕ) : Set ℕ) = insert n K := by
          ext k; by_cases hk : k = n
          · subst hk; simp only [K, mem_symmDiff, Finset.mem_coe, hn] at hK; simp [mem_symmDiff]; tauto
          · simp [K, mem_symmDiff, hk]
        rw [e]; exact s.conj_insert hK
  have := key h.toFinset I
  rwa [h.coe_toFinset, symmDiff_symmDiff_cancel_left] at this

/-! ### Infinite changes give nonconjugate subalgebras -/

lemma acomm {a a' : ℕ → H →L[ℂ] H} (ha : ∀ n F, ‖a n F‖ ≤ ‖F‖) (ha' : ∀ n F, ‖a' n F‖ ≤ ‖F‖)
    (hm : ∀ n, a n ∈ vN s.S) (hc : ∀ n, Comm s.S (a' n)) (hx : ∀ n, a n s.ξ = a' n s.ξ)
    (hl : ∀ F, Tendsto (fun n => a n F - a' n F) atTop (𝓝 0)) {u} (hu : u ∈ vN s.S) (F : H) :
    Tendsto (fun n => u (a n F) - a n (u F)) atTop (𝓝 0) := by
  have h0 := dense_tendsto (T := fun n => u * a n - a n * u) (C := 2 * ‖u‖) s.hD ?_ ?_ F
  · exact h0
  · intro n F
    change ‖u (a n F) - a n (u F)‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    have h1 := (u.le_opNorm (a n F)).trans (mul_le_mul_of_nonneg_left (ha n F) (norm_nonneg _))
    have h2 := (ha n (u F)).trans (u.le_opNorm F)
    linarith
  · intro F hF
    obtain ⟨c, hcc, rfl⟩ := s.hDξ F hF
    have h1 := ((c.continuous.tendsto _).comp (hl (u s.ξ))).neg
    simp only [map_zero, neg_zero] at h1
    refine h1.congr fun n => ?_
    simp only [Function.comp]
    have e1 : c * (u * a n - a n * u) = (u * a n - a n * u) * c :=
      mem_vN.1 (sub_mem (mul_mem hu (hm n)) (mul_mem (hm n) hu)) _ hcc
    change -(c (a n (u s.ξ) - a' n (u s.ξ))) = ((u * a n - a n * u) * c) s.ξ
    rw [← e1, mulA, ← map_neg]
    congr 1
    change _ = u (a n s.ξ) - a n (u s.ξ)
    rw [hx, ← mulA u, ← mem_vN.1 hu _ (hc n), mulA]; abel

lemma d_iso (n F) : ‖s.d n F‖ = ‖F‖ := isom_of (by rw [s.d_star, s.d_sq]) F
lemma v_iso (n F) : ‖s.v n F‖ = ‖F‖ := isom_of (by rw [s.v_star, s.v_sq]) F
lemma v'_iso (n F) : ‖s.v' n F‖ = ‖F‖ := isom_of (by rw [s.v'_star, s.v'_sq]) F
lemma v_lim (F) : Tendsto (fun n => s.v n F - s.v' n F) atTop (𝓝 0) := by
  refine dense_tendsto (T := fun n => s.v n - s.v' n) (C := 2) s.hD (fun n F => ?_) (fun F hF => ?_) F
  · change ‖s.v n F - s.v' n F‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    have h1 := s.v_iso n F; have h2 := s.v'_iso n F; linarith
  · exact tendsto_zero_iff_norm_tendsto_zero.2 (s.hsum F hF).tendsto_atTop_zero
lemma d_lim (F) : Tendsto (fun n => s.d n F - s.d' n F) atTop (𝓝 0) := by
  refine dense_tendsto (T := fun n => s.d n - s.d' n) (C := 2) s.hD (fun n F => ?_) s.hlim F
  change ‖s.d n F - s.d' n F‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  have := s.d'_le n F
  have h1 := s.d_iso n F; linarith

lemma ac_v {u} (hu : u ∈ vN s.S) (F : H) : Tendsto (fun n => u (s.v n F) - s.v n (u F)) atTop (𝓝 0) :=
  s.acomm (fun n F => (s.v_iso n F).le) (fun n F => (s.v'_iso n F).le) s.v_mem s.v'_c s.v_xi s.v_lim hu F
lemma ac_d {u} (hu : u ∈ vN s.S) (F : H) : Tendsto (fun n => u (s.d n F) - s.d n (u F)) atTop (𝓝 0) :=
  s.acomm (fun n F => (s.d_iso n F).le) s.d'_le (fun n => s.hA _ (s.d_mem n)) s.d'_c s.d_xi s.d_lim hu F

/-- `V_J` commutes with `d_n` if `n ∉ J`. -/
lemma d_mem_C {J : Set ℕ} {n} (hn : n ∉ J) : s.d n ∈ s.C J := by
  have h : ∀ N, P J s.Q N * s.d n = s.d n * P J s.Q N := fun N => P_comm N fun m _ hm => by
    have hne : m ≠ n := by rintro rfl; exact hn hm
    have h1 : s.w m * s.d n = s.d n * s.w m := by
      simp only [w, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, s.dv_ne n m hne]
    rw [Q, mul_assoc, mem_vN.1 (s.hA _ (s.d_mem n)) _ (s.w'_c m), ← mul_assoc, h1, mul_assoc]
  have h2 : s.V J * s.d n = s.d n * s.V J := by
    ext1 F
    refine tendsto_nhds_unique (s.V_lim J (s.d n F)) ((((s.d n).continuous.tendsto _).comp (s.V_lim J F)).congr fun N => ?_)
    exact (congrArg (fun T : H →L[ℂ] H => T F) (h N)).symm
  rw [mem_C, mul_assoc, ← h2, ← mul_assoc, V_u1, one_mul]; exact s.d_mem n

lemma vd_mem_C {I : Set ℕ} {n} (hn : n ∈ I) : Complex.I • (s.v n * s.d n) ∈ s.C I := by
  have hII : (Complex.I * Complex.I) = -1 := Complex.I_mul_I
  set a := Complex.I • (s.v n * s.d n) with ha
  have hdM := s.hA _ (s.d_mem n)
  have haM : a ∈ vN s.S := smul_mem_vN _ (mul_mem (s.v_mem n) hdM)
  have hd : ∀ m, m ≠ n → s.Q m * s.d n = s.d n * s.Q m := fun m hne => by
    have h1 : s.w m * s.d n = s.d n * s.w m := by
      simp only [w, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, s.dv_ne n m hne]
    rw [Q, mul_assoc, mem_vN.1 hdM _ (s.w'_c m), ← mul_assoc, h1, mul_assoc]
  have hv : ∀ m, s.Q m * s.v n = s.v n * s.Q m := fun m => by
    have h1 : s.w m * s.v n = s.v n * s.w m := by
      simp only [w, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, s.vv n m]
    rw [Q, mul_assoc, mem_vN.1 (s.v_mem n) _ (s.w'_c m), ← mul_assoc, h1, mul_assoc]
  have hq : s.Q n * s.d n = a * s.Q n := by
    have h1 : s.w n * s.d n = a * s.w n := by
      have h3 : s.v n * s.d n * s.v n = -s.d n := by
        rw [mul_assoc, s.dv, mul_neg, ← mul_assoc, s.v_sq, one_mul]
      simp only [ha, w, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, h3, smul_neg, smul_smul, hII]
      module
    rw [Q, mul_assoc, mem_vN.1 hdM _ (s.w'_c n), ← mul_assoc, h1, mul_assoc]
  have h : ∀ N, P I s.Q (n + 1 + N) * s.d n = a * P I s.Q (n + 1 + N) := by
    intro N
    induction N with
    | zero =>
      have e1 : P I s.Q n * a = a * P I s.Q n := P_comm n fun m hm _ => by
        rw [ha, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hv, mul_assoc, hd m (by omega), mul_assoc]
      rw [add_zero, P_succ_mem hn, mul_assoc, hq, ← mul_assoc, e1, mul_assoc]
    | succ N ih =>
      rw [← add_assoc]
      by_cases hN : n + 1 + N ∈ I
      · rw [P_succ_mem hN, mul_assoc, hd _ (by omega), ← mul_assoc, ih, mul_assoc]
      · rw [P_succ_not hN, ih]
  have h2 : s.V I * s.d n = a * s.V I := by
    ext1 F
    refine tendsto_nhds_unique ((s.V_lim I (s.d n F)).comp (tendsto_add_atTop_nat (n + 1)))
      ((((a : H →L[ℂ] H).continuous.tendsto _).comp ((s.V_lim I F).comp (tendsto_add_atTop_nat (n + 1)))).congr fun N => ?_)
    simp only [Function.comp]
    rw [add_comm N]
    exact (congrArg (fun T : H →L[ℂ] H => T F) (h N)).symm
  rw [mem_C, mul_assoc, ← h2, ← mul_assoc, V_u1, one_mul]; exact s.d_mem n

lemma C_comm {I a b} (ha : a ∈ s.C I) (hb : b ∈ s.C I) : a * b = b * a := by
  have := s.hab _ (s.mem_C.1 ha) _ (s.mem_C.1 hb)
  have e : ∀ x y, s.V I * ((star (s.V I) * x * s.V I) * (star (s.V I) * y * s.V I)) * star (s.V I) = x * y := by
    intro x y
    calc _ = (s.V I * star (s.V I)) * x * (s.V I * star (s.V I)) * y * (s.V I * star (s.V I)) := by simp only [mul_assoc]
      _ = _ := by rw [V_u2]; simp only [one_mul, mul_one]
  rw [← e a b, ← e b a, this]

lemma not_conj {I J : Set ℕ} (h : (I \ J).Infinite) : ¬ UConj (vN s.S) (s.C I) (s.C J) := by
  rintro ⟨u, hu, h1, h2, h3⟩
  have hu' : ∀ F, ‖u F‖ = ‖F‖ := isom_of h2
  -- the three error terms
  have t1 := s.ac_d (star_mem hu) s.ξ
  have t2 := s.ac_v (star_mem hu) s.ξ
  have t3 := s.ac_d (star_mem hu) s.ξ
  have T := (tendsto_zero_iff_norm_tendsto_zero.1 t1).add (tendsto_zero_iff_norm_tendsto_zero.1 t2)
  have T' : Tendsto (fun n => ‖star u (s.d n s.ξ) - s.d n (star u s.ξ)‖ + ‖star u (s.v n s.ξ) - s.v n (star u s.ξ)‖ +
      ‖star u (s.v n (s.d n s.ξ)) - s.v n (s.d n (star u s.ξ))‖) atTop (𝓝 0) := by
    have t4 := s.acomm (a := fun n => s.v n * s.d n) (a' := fun n => s.d' n * s.v' n)
      (fun n F => by rw [mulA, v_iso, d_iso]) (fun n F => by rw [mulA]; exact (s.d'_le n _).trans (s.v'_iso n F).le)
      (fun n => mul_mem (s.v_mem n) (s.hA _ (s.d_mem n)))
      (fun n => by
        intro t ht
        have a1 := s.d'_c n t ht; have a2 := s.v'_c n t ht
        exact ⟨by rw [← mul_assoc, a1.1, mul_assoc, a2.1, mul_assoc],
          by rw [← mul_assoc, a1.2, mul_assoc, a2.2, mul_assoc]⟩)
      (fun n => by
        rw [mulA, mulA, s.d_xi, ← mulA, ← mem_vN.1 (s.v_mem n) _ (s.d'_c n), mulA, s.v_xi]) ?_ (star_mem hu) s.ξ
    · have := T.add (tendsto_zero_iff_norm_tendsto_zero.1 t4)
      simpa using this
    · intro F
      have b1 := s.d_lim F; have b2 := s.v_lim F
      have b3 := (tendsto_zero_iff_norm_tendsto_zero.1 b1).add (tendsto_zero_iff_norm_tendsto_zero.1 b2)
      rw [add_zero] at b3
      refine squeeze_zero_norm (fun n => ?_) b3
      have : (s.v n * s.d n) F - (s.d' n * s.v' n) F = s.v n (s.d n F - s.d' n F) + s.d' n (s.v n F - s.v' n F) := by
        rw [map_sub, map_sub, ← mulA, ← mulA (s.v n) (s.d' n), ← mem_vN.1 (s.v_mem n) _ (s.d'_c n), mulA, mulA, mulA]; abel
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add (s.v_iso n _).le (s.d'_le n _))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 T') 1 one_pos
  obtain ⟨n, hn, hnN⟩ := h.exists_gt N
  have hsm := hN n hnN.le
  rw [Real.dist_eq, sub_zero, abs_lt] at hsm
  have hb := (h3 _).1 (s.vd_mem_C hn.1)
  have hcm := s.C_comm hb (s.d_mem_C hn.2)
  set c := s.v n * s.d n with hc
  have hcm' : u * c * star u * s.d n = s.d n * (u * c * star u) := by
    have : ∀ x y : H →L[ℂ] H, Complex.I • x = Complex.I • y → x = y := fun x y h =>
      smul_right_injective _ Complex.I_ne_zero h
    apply this
    rw [← smul_mul_assoc, ← mul_smul_comm]
    simpa only [mul_smul_comm, smul_mul_assoc] using hcm
  have e0 : u (c (star u (s.d n s.ξ))) = s.d n (u (c (star u s.ξ))) := congrArg (fun T : H →L[ℂ] H => T s.ξ) hcm'
  have huu : ∀ F, u (star u F) = F := fun F => congrArg (fun T : H →L[ℂ] H => T F) h1
  -- left side is close to `v_n ξ`
  have ciso : ∀ F, ‖c F‖ = ‖F‖ := fun F => by rw [hc, mulA, v_iso, d_iso]
  have e1 : ‖u (c (star u (s.d n s.ξ))) - s.v n s.ξ‖ ≤ ‖star u (s.d n s.ξ) - s.d n (star u s.ξ)‖ +
      ‖star u (s.v n s.ξ) - s.v n (star u s.ξ)‖ := by
    have : u (c (star u (s.d n s.ξ))) - s.v n s.ξ = u (c (star u (s.d n s.ξ) - s.d n (star u s.ξ))) -
        u (star u (s.v n s.ξ) - s.v n (star u s.ξ)) := by
      have h5 : c (s.d n (star u s.ξ)) = s.v n (star u s.ξ) := by
        rw [← mulA, hc, mul_assoc, s.d_sq, mul_one]
      rw [map_sub, map_sub, map_sub, h5, huu]; abel
    rw [this]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [hu', hu', ciso]
  have e2 : ‖s.d n (u (c (star u s.ξ))) + s.v n s.ξ‖ ≤ ‖star u (s.v n (s.d n s.ξ)) - s.v n (s.d n (star u s.ξ))‖ := by
    have h5 : s.d n (c s.ξ) = - s.v n s.ξ := by
      rw [← mulA, hc, ← mul_assoc, s.dv, neg_mul, mul_assoc, s.d_sq, mul_one]; rfl
    have : s.d n (u (c (star u s.ξ))) + s.v n s.ξ = - s.d n (u (star u (c s.ξ) - c (star u s.ξ))) := by
      rw [map_sub, map_sub, huu, h5]; abel
    rw [this, norm_neg, d_iso, hu']; exact le_rfl
  have e3 : ‖(2 : ℂ) • s.v n s.ξ‖ ≤ ‖u (c (star u (s.d n s.ξ))) - s.v n s.ξ‖ + ‖s.d n (u (c (star u s.ξ))) + s.v n s.ξ‖ := by
    have : (2 : ℂ) • s.v n s.ξ = (s.d n (u (c (star u s.ξ))) + s.v n s.ξ) - (u (c (star u (s.d n s.ξ))) - s.v n s.ξ) := by
      rw [e0, two_smul]; abel
    rw [this, add_comm (‖u _ - _‖)]; exact norm_sub_le _ _
  rw [norm_smul, v_iso, s.hξ] at e3
  norm_num at e3
  linarith [hsm.2]

/-- The subalgebras are conjugate exactly when the index sets differ by finitely many elements. -/
theorem conj_iff {I J : Set ℕ} : UConj (vN s.S) (s.C I) (s.C J) ↔ (symmDiff I J).Finite := by
  refine ⟨fun h => ?_, s.conj_finite⟩
  by_contra hinf
  have : (I \ J).Infinite ∨ (J \ I).Infinite := by
    by_contra hcon
    simp only [not_or, not_infinite] at hcon
    exact hinf (hcon.1.union hcon.2)
  rcases this with h1 | h1
  · exact s.not_conj h1 h
  · exact s.not_conj h1 h.symm

end Sys
end PopaMixing
