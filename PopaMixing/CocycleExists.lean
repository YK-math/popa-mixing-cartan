module

public import Mathlib
public import PopaMixing.Space
public import PopaMixing.Cocycle

@[expose] public section

/-! The central cocycles of the constructed action. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace PopaMixing

noncomputable def tt (n : ℕ) (x : Xs) : Grp := Grp.mk 1 (DFinsupp.single n (td n (cx (n + 1) x 1)))
noncomputable def bbt (n : ℕ) (x : Xs) : Bool := bt n (cx (n + 1) x 1)

lemma tt_h_self (n x) : (tt n x).h n = td n (cx (n + 1) x 1) := DFinsupp.single_eq_same
lemma tt_h_ne {n i} (x) (h : n ≠ i) : (tt n x).h i = 0 := DFinsupp.single_eq_of_ne (Ne.symm h)
lemma tt_g (n x) : (tt n x).g = 1 := rfl

lemma meas_ev {n : ℕ} (v : FF) : Measurable fun x : Xs => cx n x v := (measurable_pi_apply v).comp (meas_cx n)

/-- Moving by `τ_n` does not change the coordinate at a vertex with the same direction. -/
lemma move {n : ℕ} (x : Xs) (v : FF) (h : td n (cx (n + 1) x v) = td n (cx (n + 1) x 1)) {k} (hk : k ≤ n) :
    cx k (tt n x • x) v = cx k x v := by
  have h1 := cx_low (tt n x) x (N := n + 1) (fun i hi => tt_h_ne x (by omega)) v
  rw [tt_g, inv_one, one_mul] at h1
  have h2 : pj n (cx (n + 1) (tt n x • x) v) = pj n (cx (n + 1) x v) := by
    rw [h1, pj_ac_dir _ (by rw [tt_h_self, h]), ac_congr n (k := 0) (fun i hi => tt_h_ne x (by omega)), ac_zero]
  rw [cx_pj, cx_pj] at h2
  rw [← cx_dnn hk, h2, cx_dnn hk]

lemma step_eq {n m : ℕ} (x : Xs) (h : m ≤ n) :
    cx (n + 1) (tt m x • x) 1 = ac (n + 1) (tt m x).h (cx (n + 1) x 1) := by
  have := cx_low (tt m x) x (N := n + 1) (fun i hi => tt_h_ne x (by omega)) 1
  rwa [tt_g, inv_one, one_mul] at this

lemma td_inv (n m x) : td n (cx (n + 1) (tt m x • x) 1) = td n (cx (n + 1) x 1) := by
  by_cases h : m ≤ n
  · rw [step_eq x h, td_ac]
  · rw [move x 1 rfl (by omega)]

/-- Edge events. -/
def Ed (n : ℕ) (v : FF) : Set Xs :=
  {x | ¬ (td n (cx (n + 1) x v) = td n (cx (n + 1) x 1) ∧ bt n (cx (n + 1) x v) = bt n (cx (n + 1) x 1))}

lemma Ed_le (n v) : mu.real (Ed n v) ≤ v.norm * (1 / 2) ^ n := by
  have hU : MeasurableSet {x : FF → Sn (n + 1) | ¬ (td n (x v) = td n (x 1) ∧ bt n (x v) = bt n (x 1))} :=
    show MeasurableSet ((fun x : FF → Sn (n + 1) => (x v, x 1)) ⁻¹'
      {q : Sn (n + 1) × Sn (n + 1) | ¬ (td n q.1 = td n q.2 ∧ bt n q.1 = bt n q.2)}) from
    ((measurable_pi_apply v).prodMk (measurable_pi_apply 1)) .of_discrete
  have h := mu_cx hU
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (del_ne_top n)) (nu_edge n v)
  rw [ENNReal.toReal_mul, del_toReal] at h2
  have h3 : mu.real (Ed n v) = _ := h
  rw [h3, measureReal_def]; simpa using h2

lemma smul_one (γ : Grp) (x : Xs) {n} (h : bb γ.h ≤ n) :
    td n (cx (n + 1) (γ • x) 1) = td n (cx (n + 1) x γ.g⁻¹) ∧ bt n (cx (n + 1) (γ • x) 1) = bt n (cx (n + 1) x γ.g⁻¹) := by
  rw [cx_smul' γ x (by omega), mul_one]
  exact ⟨td_ac _ _ _, bt_ac_zero _ (bb_spec h)⟩

lemma sqrt_geo (C : ℝ) {f : ℕ → ℝ} (N : ℕ) (h : ∀ n ≥ N, f n ≤ C * (1 / 2) ^ n) (hC : 0 ≤ C) : Summable fun n => √(f n) := by
  have h1 : Summable fun n : ℕ => √C * (√(1 / 2)) ^ n :=
    (summable_geometric_of_lt_one (Real.sqrt_nonneg _) (by rw [Real.sqrt_lt' one_pos]; norm_num)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat h1 ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hC, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num)]
  exact h n hn

noncomputable def cocy : Cocy Grp Xs mu where
  t := tt
  t_meas n := (Measurable.of_discrete (f := fun s : Sn (n + 1) => Grp.mk 1 (DFinsupp.single n (td n s)))).comp (meas_ev 1)
  t_fin n := (finite_range fun c : KK n => Grp.mk 1 (DFinsupp.single n c)).subset (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)
  t_comm n x γ := Grp.ext' (by rw [Grp.g_mul, Grp.g_mul, tt_g, one_mul, mul_one]) (by rw [Grp.h_mul, Grp.h_mul, add_comm])
  t_sq n x := Grp.ext' (by rw [Grp.g_mul, tt_g, one_mul]; rfl) (by
    rw [Grp.h_mul, Grp.h_one, tt, Grp.h_mk, ← DFinsupp.single_add]
    have : td n (cx (n + 1) x 1) + td n (cx (n + 1) x 1) = 0 := funext fun i => CharTwo.add_self_eq_zero _
    rw [this, DFinsupp.single_zero])
  t_inv n m x := by rw [tt, td_inv]; rfl
  b := bbt
  b_meas n := (Measurable.of_discrete (f := bt n)).comp (meas_ev 1)
  b_flip n x := by rw [bbt, step_eq x le_rfl, bt_ac_dir _ (tt_h_self n x)]; rfl
  b_ne n m x h := by
    by_cases hm : m ≤ n
    · rw [bbt, step_eq x hm, bt_ac_zero _ (tt_h_ne x h)]; rfl
    · rw [bbt, move x 1 rfl (by omega)]; rfl
  t_sum γ := by
    refine sqrt_geo γ.g⁻¹.norm (bb γ.h) (fun n hn => (measureReal_mono ?_).trans (Ed_le n γ.g⁻¹)) (by positivity)
    intro x hx hcon
    refine hx ?_
    rw [tt, (smul_one γ x hn).1, hcon.1]; rfl
  b_lim γ := by
    have h1 : Tendsto (fun n : ℕ => (γ.g⁻¹.norm : ℝ) * (1 / 2) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)).const_mul (γ.g⁻¹.norm : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h1
    filter_upwards [eventually_ge_atTop (bb γ.h)] with n hn
    refine (measureReal_mono ?_).trans (Ed_le n γ.g⁻¹)
    intro x hx hcon
    refine hx ?_
    rw [bbt, (smul_one γ x hn).2, hcon.2]; rfl
  B := Cyl
  B_pi := Cyl_pi
  B_gen := Cyl_gen
  B_univ := Cyl_univ
  B_m _ h := Cyl_m h
  B_sum := by
    rintro _ ⟨M, r, U, hU, hd, rfl⟩
    refine sqrt_geo ((ball r).card * r) M (fun n hn => ?_) (by positivity)
    have h1 : {x : Xs | ¬(tt n x • x ∈ cx M ⁻¹' U ↔ x ∈ cx M ⁻¹' U)} ⊆ ⋃ v ∈ ball r, Ed n v := by
      intro x hx
      by_contra hcon
      simp only [mem_iUnion, not_exists] at hcon
      refine hx (hd _ _ fun v hv => move x v ?_ hn)
      exact (not_not.1 (hcon v hv)).1
    refine (measureReal_mono h1 (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul (ball r) (fun v => mu.real (Ed n v)) ((r : ℝ) * (1 / 2) ^ n) fun v hv => (Ed_le n v).trans ?_).trans (by rw [nsmul_eq_mul, mul_assoc])
    rw [mem_ball] at hv
    gcongr

end PopaMixing
