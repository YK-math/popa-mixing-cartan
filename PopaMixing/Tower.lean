module

public import Mathlib
public import PopaMixing.LevelChain

@[expose] public section

/-! The tower of levels and the consistent laws on it. -/
open MeasureTheory Set
open scoped ENNReal
namespace PopaMixing

noncomputable def del (n : ℕ) : ℝ≥0∞ := (2⁻¹) ^ n
noncomputable def aa (n : ℕ) : ℝ≥0∞ := (del n - del (n + 1)) / (1 - del (n + 1))

lemma del_le (n) : del n ≤ 1 := pow_le_one₀ zero_le (by simp)
lemma del_anti (n) : del (n + 1) ≤ del n := by
  unfold del; rw [pow_succ]; exact mul_le_of_le_one_right zero_le (by simp)
lemma del_succ_lt (n) : del (n + 1) < 1 := by
  unfold del; exact pow_lt_one₀ zero_le (by simp) (by simp)
lemma del_ne_top (n) : del n ≠ ⊤ := ne_top_of_le_ne_top (by simp) (del_le n)
lemma del_toReal (n) : (del n).toReal = (1 / 2) ^ n := by simp [del]

lemma aa_le (n) : aa n ≤ 1 := by
  unfold aa
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]; exact tsub_le_tsub_right (del_le n) _

lemma del_aa (n) : (1 - del (n + 1)) * aa n = del n - del (n + 1) := by
  unfold aa
  exact ENNReal.mul_div_cancel (tsub_pos_of_lt (del_succ_lt n)).ne' (by simp)

/-- Level zero: a fair coin. -/
noncomputable def lev0 : Level where
  S := Bool
  p := coin (1 / 2)
  R := fun _ => coin (1 / 2)
  rev := fun s s' => mul_comm _ _
  act := fun _ s => s
  act_zero := fun _ => rfl
  act_add := fun _ _ _ => rfl
  act_p := fun _ _ => rfl
  act_R := fun _ _ _ => rfl

noncomputable def lev : ℕ → Level
  | 0 => lev0
  | n + 1 => (lev n).next n (aa n) (aa_le n)

abbrev Sn (n : ℕ) : Type := (lev n).S

instance (n) : Nonempty (Sn n) := nonempty_of_isProbabilityMeasure (lev n).p

def toSt (n) (s : Sn (n + 1)) : St n (Sn n) := s
def pj (n) (s : Sn (n + 1)) : Sn n := (toSt n s).z 0
def td (n) (s : Sn (n + 1)) : KK n := (toSt n s).t
def bt (n) (s : Sn (n + 1)) : Bool := (toSt n s).b 0

lemma td_ne (n) (s : Sn (n + 1)) : td n s ≠ 0 := (toSt n s).ht

noncomputable def ac (n) (h : ∀ i, KK i) (s : Sn n) : Sn n := (lev n).act h s

lemma ac_zero (n s) : ac n 0 s = s := (lev n).act_zero s
lemma ac_add (n h k s) : ac n (h + k) s = ac n h (ac n k s) := (lev n).act_add h k s
lemma toSt_ac (n h s) : toSt n (ac (n + 1) h s) = (toSt n s).act (h n) (ac n h) := rfl

lemma ac_congr : ∀ (n) {h k : ∀ i, KK i}, (∀ i < n, h i = k i) → ac n h = ac n k
  | 0, _, _, _ => rfl
  | n + 1, h, k, H => by
    have := ac_congr n fun i hi => H i (by omega)
    ext1 s
    change (toSt n s).act (h n) (ac n h) = (toSt n s).act (k n) (ac n k)
    rw [this, H n (by omega)]

lemma pj_ac (n h s) : pj n (ac (n + 1) h s) = ac n h ((toSt n s).z (h n)) := by
  rw [pj, toSt_ac]; simp [St.act]
lemma pj_ac_zero {n h} (s) (h0 : h n = 0) : pj n (ac (n + 1) h s) = ac n h (pj n s) := by
  rw [pj_ac, h0]; rfl
lemma pj_ac_dir {n h} (s) (h0 : h n = td n s) : pj n (ac (n + 1) h s) = ac n h (pj n s) := by
  rw [pj_ac, h0, pj]
  have := (toSt n s).hz 0
  rw [zero_add] at this
  exact congrArg _ this
lemma td_ac (n h s) : td n (ac (n + 1) h s) = td n s := rfl
lemma bt_ac_zero {n h} (s) (h0 : h n = 0) : bt n (ac (n + 1) h s) = bt n s := by
  rw [bt, toSt_ac]; simp [St.act, h0]; rfl
lemma bt_ac_dir {n h} (s) (h0 : h n = td n s) : bt n (ac (n + 1) h s) = !bt n s := by
  rw [bt, toSt_ac]; simp only [St.act, h0]; exact (toSt n s).hb 0

/-- The projection from level `m` to level `n ≤ m`. -/
noncomputable def dnn (n : ℕ) : ∀ m, Sn m → Sn n
  | 0, s => if h : n = 0 then h ▸ s else Classical.arbitrary _
  | m + 1, s => if h : n = m + 1 then h ▸ s else dnn n m (pj m s)

lemma dnn_self : ∀ n (s : Sn n), dnn n n s = s
  | 0, s => by simp [dnn]
  | n + 1, s => by simp [dnn]
lemma dnn_succ {n m} (h : n ≤ m) (s) : dnn n (m + 1) s = dnn n m (pj m s) := by
  rw [dnn, dif_neg (by omega)]
lemma dnn_dnn {n m k} (h : n ≤ m) (h' : m ≤ k) (s) : dnn n m (dnn m k s) = dnn n k s := by
  induction k, h' using Nat.le_induction with
  | base => rw [dnn_self]
  | succ k hk ih => rw [dnn_succ hk, dnn_succ (h.trans hk), ih]

lemma dnn_ac {n m} (hnm : n ≤ m) {h : ∀ i, KK i} (h0 : ∀ i, n ≤ i → h i = 0) (s) :
    dnn n m (ac m h s) = ac n h (dnn n m s) := by
  induction m, hnm using Nat.le_induction with
  | base => simp [dnn_self]
  | succ k hk ih => rw [dnn_succ hk, dnn_succ hk, pj_ac_zero _ (h0 k hk), ih]

noncomputable def nu (n : ℕ) : Measure (FF → Sn n) := chain (del n) (lev n).p (lev n).R

instance (n) : IsProbabilityMeasure (nu n) := chain_prob _ _ (del_le n)

lemma measurable_vmap {S T : Type} [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace T]
    (f : S → T) : Measurable fun (x : FF → S) v => f (x v) :=
  measurable_pi_iff.2 fun v => (Measurable.of_discrete (f := f)).comp (measurable_pi_apply v)

lemma nu_pj (n) : (nu (n + 1)).map (fun x v => pj n (x v)) = nu n := by
  have hK := fun s => (lev n).K_prob (aa_le n) s
  have h1 := chain_proj (n := n) (lev n).p ((lev n).K (aa n)) (del_le (n + 1))
  have h2 : chain (del (n + 1)) (lev n).p ((lev n).K (aa n)) = nu n := by
    have := chain_prob (lev n).p ((lev n).K (aa n)) (del_le (n + 1))
    refine (isChain_chain _ _ (del_le _)).unique ?_
    have hc : IsChain (nu n) (lev n).p (fun s => mixm (del n) (lev n).p ((lev n).R s)) :=
      isChain_chain (lev n).p (lev n).R (del_le n)
    convert hc using 1
    funext s
    have hF : Finite (lev n).S := inferInstance
    refine Measure.ext_of_singleton (α := (lev n).S) (fun s' => ?_)
    simp only [mixm_apply, Level.K]
    have e1 : (1 - del (n + 1)) * (1 - aa n) = 1 - del n := by
      rw [ENNReal.mul_sub (fun _ _ => by simp), mul_one, del_aa, tsub_tsub,
        add_tsub_cancel_of_le (del_anti n)]
    rw [mul_add, ← mul_assoc, ← mul_assoc, e1, del_aa, ← add_assoc, ← add_mul,
      add_tsub_cancel_of_le (del_anti n)]
  rw [← h2, ← h1]; rfl

lemma nu_dnn {n m} (h : n ≤ m) : (nu m).map (fun x v => dnn n m (x v)) = nu n := by
  induction m, h using Nat.le_induction with
  | base => simp only [dnn_self]; exact Measure.map_id
  | succ k hk ih =>
    rw [← ih, ← nu_pj k, Measure.map_map (measurable_vmap (dnn n k)) (measurable_vmap (pj k))]
    congr 1; ext x v; exact dnn_succ hk _

lemma nu_shift (n) (g : FF) : (nu n).map (shift g) = nu n :=
  have := chain_prob (lev n).p (lev n).R (del_le n)
  (isChain_chain _ _ (del_le n)).shift_inv (fun s s' => (lev n).K_rev _ s s') g

lemma nu_ac (n) (h) : (nu n).map (fun x v => ac n h (x v)) = nu n := chain_act (lev n) (del_le n) h

lemma nu_free (n r : ℕ) (g : FF) {U V : Set (FF → Sn n)} (hUm : MeasurableSet U) (hVm : MeasurableSet V)
    (hU : ∀ x y : FF → Sn n, (∀ v ∈ ball r, x v = y v) → (x ∈ U ↔ y ∈ U))
    (hV : ∀ x y : FF → Sn n, (∀ b ∈ ball r, x (g * b) = y (g * b)) → (x ∈ V ↔ y ∈ V)) :
    |(nu n).real (U ∩ V) - (nu n).real U * (nu n).real V| ≤ 4 * (1 - (1 / 2) ^ n) ^ (g.norm - 2 * r) := by
  have := chain_mix_free (lev n).p (lev n).R (del_le n) r g hUm hVm hU hV
  rwa [del_toReal] at this

lemma unifDir_le (n) (c : KK n) : unifDir n {u | u.1 = c} ≤ del n := by
  classical
  rw [unifDir, ProbabilityTheory.uniformOn_univ]
  have h1 : Measure.count {u : Dir n | u.1 = c} ≤ 1 := by
    have h0 : {u : Dir n | u.1 = c}.Subsingleton := fun a ha b hb => Subtype.ext (ha.trans hb.symm)
    rcases h0.eq_empty_or_singleton with h | ⟨a, h⟩ <;> rw [h] <;> simp
  have h2 : (2 : ℝ≥0∞) ^ n ≤ (Fintype.card (Dir n) : ℝ≥0∞) := by
    have : Fintype.card (Dir n) = 2 ^ (n + 1) - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; simp
    have h3 : 2 ^ n ≤ Fintype.card (Dir n) := by
      rw [this, pow_succ]; have := Nat.one_le_two_pow (n := n); omega
    exact_mod_cast h3
  calc _ ≤ 1 / (2 : ℝ≥0∞) ^ n := ENNReal.div_le_div h1 h2
    _ = _ := by rw [del, one_div, ENNReal.inv_pow]

lemma nu_high (n r : ℕ) (c : KK n) (hc0 : c ≠ 0) {U V : Set (FF → Sn n)}
    (hUm : MeasurableSet U) (hVm : MeasurableSet V)
    (hU : ∀ x y : FF → Sn n, (∀ v ∈ ball r, x v = y v) → (x ∈ U ↔ y ∈ U)) :
    |(nu (n + 1)).real ((fun x v => pj n (x v)) ⁻¹' U ∩ (fun x v => (toSt n (x v)).z c) ⁻¹' V)
      - (nu (n + 1)).real ((fun x v => pj n (x v)) ⁻¹' U) *
        (nu (n + 1)).real ((fun x v => (toSt n (x v)).z c) ⁻¹' V)| ≤
      4 * ((ball r).card + 1) * (1 / 2) ^ n := by
  have hK := fun s => (lev n).K_prob (aa_le n) s
  refine (chain_mix_high (n := n) (lev n).p ((lev n).K (aa n)) (del_le (n + 1)) r c hc0 hUm hVm hU).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have : ((ball r).card * del (n + 1) + unifDir n {u | u.1 = c}) ≤ ((ball r).card + 1) * del n := by
    rw [add_mul, one_mul]
    exact add_le_add (mul_le_mul_right (del_anti n) _) (unifDir_le n c)
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (del_ne_top n)) this).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, del_toReal, ENNReal.toReal_add (by simp) (by simp)]; simp

lemma nu_edge (n) (v : FF) :
    nu (n + 1) {x | ¬ (td n (x v) = td n (x 1) ∧ bt n (x v) = bt n (x 1))} ≤ v.norm * del n := by
  have hK := fun s => (lev n).K_prob (aa_le n) s
  have h := chain_edges (n := n) (lev n).p ((lev n).K (aa n)) (del_le (n + 1)) v
  refine le_trans (le_trans (measure_mono ?_) h) (mul_le_mul_right (del_anti n) _)
  intro x hx hcon
  refine hx ⟨hcon.1, ?_⟩
  exact congrFun hcon.2 0

lemma nu_zero_bit (b : Bool) : nu 0 {x | x 1 = b} = 1 / 2 := by
  have h := isChain_chain (lev 0).p (lev 0).R (del_le 0)
  have := h {1} (by constructor <;> simp [par, FreeGroup.one_eq_mk]) (fun _ => b)
  simp only [Finset.erase_singleton, Finset.prod_empty, mul_one] at this
  rw [← coin_half b]
  refine Eq.trans ?_ this
  unfold nu; congr 1; ext x; simp [cyl]

end PopaMixing
