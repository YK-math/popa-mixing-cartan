module

public import Mathlib
public import PopaMixing.Tower
public import PopaMixing.Defs

@[expose] public section

/-! The limit space and its action. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace PopaMixing

noncomputable section Top
instance (n) : TopologicalSpace (Sn n) := ⊥
instance (n) : DiscreteTopology (Sn n) := ⟨rfl⟩
instance (n) : BorelSpace (Sn n) := ⟨by
  rw [borel_eq_top_of_discrete]
  exact MeasurableSpace.ext fun s => ⟨fun _ => trivial, fun _ => .of_discrete⟩⟩
end Top

/-- The level map at every vertex. -/
def vm {S T : Type} (f : S → T) (x : FF → S) : FF → T := fun v => f (x v)

noncomputable def PP (J : Finset ℕ) : Measure (∀ j : J, FF → Sn j) :=
  (nu (J.sup id)).map fun x (j : J) => vm (dnn j (J.sup id)) x

lemma meas_fam (J : Finset ℕ) (m : ℕ) : Measurable fun (x : FF → Sn m) (j : J) => vm (dnn j m) x :=
  measurable_pi_iff.2 fun j => measurable_vmap (dnn j m)

lemma PP_eq (J : Finset ℕ) {m : ℕ} (hm : J.sup id ≤ m) :
    PP J = (nu m).map fun x (j : J) => vm (dnn j m) x := by
  rw [PP, ← nu_dnn hm, Measure.map_map (meas_fam _ _) (measurable_vmap (dnn _ m))]
  congr 1; ext x j v
  exact dnn_dnn (Finset.le_sup (f := id) j.2) hm _

lemma PP_proj : IsProjectiveMeasureFamily (α := fun n => FF → Sn n) PP := by
  intro I J hJI
  rw [PP_eq J (Finset.sup_mono hJI)]
  exact (Measure.map_map (Finset.measurable_restrict₂ (X := fun n => FF → Sn n) hJI) (meas_fam I (I.sup id))).symm

instance (J : Finset ℕ) : IsProbabilityMeasure (PP J) :=
  (Measure.isProbabilityMeasure_map_iff (meas_fam _ _).aemeasurable).2 inferInstance

noncomputable def mu0 : Measure (∀ n, FF → Sn n) := projectiveLimit (α := fun n => FF → Sn n) PP PP_proj
instance : IsProbabilityMeasure mu0 := isProbabilityMeasure_projectiveLimit (α := fun n => FF → Sn n) PP_proj
lemma mu0_lim (J : Finset ℕ) : mu0.map J.restrict = PP J := isProjectiveLimit_projectiveLimit (α := fun n => FF → Sn n) PP_proj J

lemma mu0_eval (n) : mu0.map (fun x => x n) = nu n := by
  have h1 : (fun x : ∀ n, FF → Sn n => x n) = (fun y : ∀ j : ({n} : Finset ℕ), FF → Sn j => y ⟨n, by simp⟩) ∘ ({n} : Finset ℕ).restrict := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), mu0_lim, PP_eq {n} (m := n) (by simp),
    Measure.map_map (by fun_prop) (meas_fam _ _)]
  exact nu_dnn le_rfl

lemma mu0_cons (n) : ∀ᵐ x ∂mu0, vm (pj n) (x (n + 1)) = x n := by
  have hs : MeasurableSet {y : ∀ j : ({n, n + 1} : Finset ℕ), FF → Sn j | vm (pj n) (y ⟨n + 1, by simp⟩) = y ⟨n, by simp⟩} :=
    measurableSet_eq_fun ((measurable_vmap (pj n)).comp (measurable_pi_apply _)) (measurable_pi_apply _)
  have h : ∀ᵐ y ∂PP {n, n + 1}, vm (pj n) (y ⟨n + 1, by simp⟩) = y ⟨n, by simp⟩ := by
    rw [PP_eq {n, n + 1} (m := n + 1) (by simp), ae_map_iff (meas_fam _ _).aemeasurable hs]
    refine Eventually.of_forall fun x => ?_
    funext v
    change pj n (dnn (n + 1) (n + 1) (x v)) = dnn n (n + 1) (x v)
    rw [dnn_self, dnn_succ le_rfl, dnn_self]
  rw [← mu0_lim, ae_map_iff (by fun_prop) hs] at h
  exact h

/-- The space. -/
def XX0 : Set (∀ n, FF → Sn n) := {x | ∀ n, vm (pj n) (x (n + 1)) = x n}
lemma meas_XX0 : MeasurableSet XX0 := by
  have : XX0 = ⋂ n, {x | vm (pj n) (x (n + 1)) = x n} := by ext; simp [XX0]
  rw [this]
  exact .iInter fun n => measurableSet_eq_fun ((measurable_vmap (pj n)).comp (measurable_pi_apply _)) (measurable_pi_apply _)

abbrev Xs : Type := XX0
instance : StandardBorelSpace Xs := meas_XX0.standardBorel

noncomputable def mu : Measure Xs := Measure.comap (Subtype.val : XX0 → _) mu0
def cx (n : ℕ) (x : Xs) : FF → Sn n := (x : XX0).1 n
lemma meas_cx (n) : Measurable (cx n) := (measurable_pi_apply n).comp measurable_subtype_coe

lemma map_val : (mu : Measure XX0).map (Subtype.val : XX0 → _) = mu0 := by
  rw [mu, map_comap_subtype_coe meas_XX0, Measure.restrict_eq_self_of_ae_mem]
  exact ae_all_iff.2 mu0_cons
lemma map_cx (n) : mu.map (cx n) = nu n := by
  rw [← mu0_eval n, ← map_val, Measure.map_map (by fun_prop) measurable_subtype_coe]; rfl
instance : IsProbabilityMeasure mu :=
  (Measure.isProbabilityMeasure_map_iff (meas_cx 0).aemeasurable).1 (by rw [map_cx]; infer_instance)

lemma cx_pj (n x v) : pj n (cx (n + 1) x v) = cx n x v := congrFun ((x : XX0).2 n) v
lemma cx_dnn {n m} (h : n ≤ m) (x v) : dnn n m (cx m x v) = cx n x v := by
  induction m, h using Nat.le_induction with
  | base => exact dnn_self _ _
  | succ k hk ih => rw [dnn_succ hk, cx_pj, ih]
lemma cx_ext {x y : Xs} (h : ∀ n v, cx n x v = cx n y v) : x = y :=
  Subtype.ext (funext fun n => funext fun v => h n v)

lemma mu_cx {n} {U : Set (FF → Sn n)} (hU : MeasurableSet U) : mu.real (cx n ⁻¹' U) = (nu n).real U := by
  rw [← map_cx, map_measureReal_apply (meas_cx n) hU]

/-! ### Cylinders -/

/-- `U` depends only on the vertices in the ball of radius `r`. -/
def Dep {S : Type} (r : ℕ) (U : Set (FF → S)) : Prop := ∀ x y : FF → S, (∀ v ∈ ball r, x v = y v) → (x ∈ U ↔ y ∈ U)

def Cyl : Set (Set Xs) := {B | ∃ (n r : ℕ) (U : Set (FF → Sn n)), MeasurableSet U ∧ Dep r U ∧ B = cx n ⁻¹' U}

lemma lift {n m r r'} (h : n ≤ m) (hr : r ≤ r') {U : Set (FF → Sn n)} (hU : MeasurableSet U) (hd : Dep r U) :
    MeasurableSet (vm (dnn n m) ⁻¹' U) ∧ Dep r' (vm (dnn n m) ⁻¹' U) ∧ cx n ⁻¹' U = cx m ⁻¹' (vm (dnn n m) ⁻¹' U) := by
  refine ⟨measurable_vmap (dnn n m) hU, fun x y hxy => hd _ _ fun v hv => ?_, ?_⟩
  · exact congrArg (dnn n m) (hxy v (by rw [mem_ball] at hv ⊢; omega))
  · ext x
    have : vm (dnn n m) (cx m x) = cx n x := funext fun v => cx_dnn h x v
    simp only [mem_preimage, this]

lemma Cyl_m {B} (h : B ∈ Cyl) : MeasurableSet B := by
  obtain ⟨n, r, U, hU, -, rfl⟩ := h; exact meas_cx n hU
lemma Cyl_univ : univ ∈ Cyl := ⟨0, 0, univ, .univ, fun _ _ _ => by simp, rfl⟩

lemma common {A B} (hA : A ∈ Cyl) (hB : B ∈ Cyl) : ∃ (n r : ℕ) (U V : Set (FF → Sn n)), MeasurableSet U ∧
    MeasurableSet V ∧ Dep r U ∧ Dep r V ∧ A = cx n ⁻¹' U ∧ B = cx n ⁻¹' V := by
  obtain ⟨n, r, U, hU, hd, rfl⟩ := hA
  obtain ⟨m, s, V, hV, he, rfl⟩ := hB
  obtain ⟨a1, a2, a3⟩ := lift (le_max_left n m) (le_max_left r s) hU hd
  obtain ⟨b1, b2, b3⟩ := lift (le_max_right n m) (le_max_right r s) hV he
  exact ⟨_, _, _, _, a1, b1, a2, b2, a3, b3⟩

lemma Cyl_pi : IsPiSystem Cyl := by
  intro A hA B hB _
  obtain ⟨n, r, U, V, hU, hV, dU, dV, rfl, rfl⟩ := common hA hB
  exact ⟨n, r, U ∩ V, hU.inter hV, fun x y h => and_congr (dU x y h) (dV x y h), rfl⟩

lemma Cyl_gen : (inferInstance : MeasurableSpace Xs) = MeasurableSpace.generateFrom Cyl := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun B hB => Cyl_m hB)
  have h : @Measurable Xs (∀ n, FF → Sn n) (MeasurableSpace.generateFrom Cyl) _ (fun x => (x : XX0).1) := by
    refine @measurable_pi_lambda _ _ _ (MeasurableSpace.generateFrom Cyl) _ _ fun n => ?_
    refine @measurable_pi_lambda _ _ _ (MeasurableSpace.generateFrom Cyl) _ _ fun v => ?_
    refine @measurable_to_countable' _ _ _ _ (MeasurableSpace.generateFrom Cyl) _ fun s => ?_
    refine MeasurableSpace.measurableSet_generateFrom ⟨n, v.norm, {x | x v = s},
      (show MeasurableSet ((fun x : FF → Sn n => x v) ⁻¹' {s}) from measurable_pi_apply v .of_discrete), fun x y h => ?_, rfl⟩
    simp only [mem_ofPred_eq]; rw [h v (mem_ball.2 le_rfl)]
  exact h.comap_le

/-! ### The action -/

instance : Countable Grp :=
  have : Countable (Multiplicative (Π₀ i, KK i)) := inferInstanceAs (Countable (Π₀ i, KK i))
  inferInstanceAs (Countable (FF × Multiplicative (Π₀ i, KK i)))
instance : DiscreteMeasurableSpace Grp := ⟨fun _ => trivial⟩

/-- The abelian coordinate. -/
def Grp.h (γ : Grp) : Π₀ i, KK i := Multiplicative.toAdd γ.2
def Grp.g (γ : Grp) : FF := γ.1
def Grp.mk (g : FF) (h : Π₀ i, KK i) : Grp := (g, Multiplicative.ofAdd h)
@[simp] lemma Grp.h_mk (g h) : (Grp.mk g h).h = h := rfl
@[simp] lemma Grp.g_mk (g h) : (Grp.mk g h).g = g := rfl
lemma Grp.h_mul (γ δ : Grp) : (γ * δ).h = γ.h + δ.h := rfl
lemma Grp.g_mul (γ δ : Grp) : (γ * δ).g = γ.g * δ.g := rfl
lemma Grp.h_one : (1 : Grp).h = 0 := rfl
lemma Grp.g_one : (1 : Grp).g = 1 := rfl
lemma Grp.ext' {γ δ : Grp} (h1 : γ.g = δ.g) (h2 : γ.h = δ.h) : γ = δ := Prod.ext h1 h2

lemma exists_bb (h : Π₀ i, KK i) : ∃ N, ∀ i, N ≤ i → h i = 0 := by
  refine ⟨h.support.sup (· + 1), fun i hi => ?_⟩
  by_contra hne
  have : i + 1 ≤ _ := Finset.le_sup (f := (· + 1)) (DFinsupp.mem_support_iff.2 hne)
  omega
noncomputable def bb (h : Π₀ i, KK i) : ℕ := (exists_bb h).choose
lemma bb_spec {h : Π₀ i, KK i} {i} (hi : bb h ≤ i) : h i = 0 := (exists_bb h).choose_spec i hi

noncomputable def actf (γ : Grp) (x : Xs) (n : ℕ) (v : FF) : Sn n :=
  dnn n (max n (bb γ.h)) (ac _ γ.h (cx _ x (γ.g⁻¹ * v)))

lemma actf_eq (γ : Grp) (x : Xs) {n m : ℕ} (h1 : n ≤ m) (h2 : bb γ.h ≤ m) (v) :
    actf γ x n v = dnn n m (ac m γ.h (cx m x (γ.g⁻¹ * v))) := by
  have hK : max n (bb γ.h) ≤ m := max_le h1 h2
  rw [actf, ← cx_dnn hK x, ← dnn_ac hK fun i hi => bb_spec ((le_max_right _ _).trans hi), dnn_dnn (le_max_left _ _) hK]

noncomputable instance : SMul Grp Xs := ⟨fun γ x => ⟨actf γ x, fun n => funext fun v => by
  change pj n (actf γ x (n + 1) v) = _
  rw [actf_eq γ x (le_max_left (n + 1) (bb γ.h)) (le_max_right _ _),
    actf_eq γ x (n.le_succ.trans (le_max_left (n + 1) (bb γ.h))) (le_max_right _ _),
    ← dnn_dnn n.le_succ (le_max_left (n + 1) (bb γ.h)), dnn_succ le_rfl, dnn_self]⟩⟩

lemma cx_smul (γ : Grp) (x : Xs) {n m : ℕ} (h1 : n ≤ m) (h2 : bb γ.h ≤ m) (v) :
    cx n (γ • x) v = dnn n m (ac m γ.h (cx m x (γ.g⁻¹ * v))) := actf_eq γ x h1 h2 v
lemma cx_smul' (γ : Grp) (x : Xs) {n : ℕ} (h : bb γ.h ≤ n) (v) :
    cx n (γ • x) v = ac n γ.h (cx n x (γ.g⁻¹ * v)) := by rw [cx_smul γ x le_rfl h, dnn_self]

noncomputable instance : MulAction Grp Xs where
  one_smul x := cx_ext fun n v => by
    rw [cx_smul 1 x (le_max_left n _) (le_max_right n _), Grp.h_one, Grp.g_one, DFinsupp.coe_zero, ac_zero, inv_one, one_mul, cx_dnn (le_max_left _ _)]
  mul_smul γ δ x := cx_ext fun n v => by
    set m := n + bb γ.h + bb δ.h + bb (γ * δ).h
    rw [cx_smul (γ * δ) x (m := m) (by omega) (by omega), cx_smul γ (δ • x) (m := m) (by omega) (by omega),
      cx_smul' δ x (n := m) (by omega), Grp.h_mul, Grp.g_mul, DFinsupp.coe_add, ac_add, mul_inv_rev, mul_assoc]

instance : MeasurableConstSMul Grp Xs := ⟨fun γ => by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun n => measurable_pi_iff.2 fun v => ?_)
  exact (Measurable.of_discrete (f := fun s => dnn n (max n (bb γ.h)) (ac _ γ.h s))).comp
    ((measurable_pi_apply (γ.g⁻¹ * v)).comp (meas_cx _))⟩

lemma cx_low (γ : Grp) (x : Xs) {N} (h : ∀ i, N ≤ i → γ.h i = 0) (v) :
    cx N (γ • x) v = ac N γ.h (cx N x (γ.g⁻¹ * v)) := by
  rw [cx_smul γ x (le_max_left N (bb γ.h)) (le_max_right _ _), dnn_ac (le_max_left N (bb γ.h)) h, cx_dnn (le_max_left _ _)]

/-- The effect of `γ` at a high level. -/
noncomputable def am (γ : Grp) (m : ℕ) (x : FF → Sn m) : FF → Sn m := vm (ac m γ.h) (shift γ.g x)
lemma cx_am (γ : Grp) (x : Xs) {m} (h : bb γ.h ≤ m) : cx m (γ • x) = am γ m (cx m x) := funext fun v => cx_smul' γ x h v
lemma meas_am (γ m) : Measurable (am γ m) := (measurable_vmap (ac m γ.h)).comp (measurable_shift γ.g)
lemma nu_am (γ m) : (nu m).map (am γ m) = nu m := by
  have := Measure.map_map (μ := nu m) (measurable_vmap (ac m γ.h)) (measurable_shift γ.g)
  rw [nu_shift, nu_ac] at this
  exact this.symm

lemma map_smul_mu (γ : Grp) : mu.map (γ • ·) = mu := by
  have hm : Measurable fun x : Xs => γ • x := measurable_const_smul γ
  have : IsProbabilityMeasure (mu.map (γ • ·)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ext_of_generate_finite Cyl Cyl_gen Cyl_pi (fun B hB => ?_) (by simp)
  obtain ⟨n, r, U, hU, hd, rfl⟩ := hB
  obtain ⟨a1, -, a3⟩ := lift (le_max_left n (bb γ.h)) le_rfl hU hd
  set m := max n (bb γ.h)
  rw [a3, Measure.map_apply hm (meas_cx m a1)]
  have e : (fun x : Xs => γ • x) ⁻¹' (cx m ⁻¹' (vm (dnn n m) ⁻¹' U)) = cx m ⁻¹' (am γ m ⁻¹' (vm (dnn n m) ⁻¹' U)) := by
    ext x
    have hx : cx m (γ • x) = am γ m (cx m x) := cx_am γ x (le_max_right n (bb γ.h))
    simp only [mem_preimage, hx]
  rw [e, ← Measure.map_apply (meas_cx m) (meas_am γ m a1), ← Measure.map_apply (meas_cx m) a1, map_cx,
    ← Measure.map_apply (meas_am γ m) a1, nu_am]

instance : SMulInvariantMeasure Grp Xs mu := ⟨fun γ s hs => by
  rw [← Measure.map_apply (measurable_const_smul γ) hs, map_smul_mu]⟩
lemma mu_inv (γ : Grp) {s : Set Xs} (hs : MeasurableSet s) : mu.real ((γ • ·) ⁻¹' s) = mu.real s := by
  rw [measureReal_def, measure_preimage_smul_of_nullMeasurableSet hs.nullMeasurableSet]; rfl

/-! ### Mixing on cylinders -/

lemma mix_free' {N r} {U V : Set (FF → Sn N)} (hU : MeasurableSet U) (hV : MeasurableSet V) (dU : Dep r U) (dV : Dep r V)
    (γ : Grp) (h : ∀ x : Xs, cx N (γ • x) = am γ N (cx N x)) :
    |mu.real (cx N ⁻¹' U ∩ (γ • ·) ⁻¹' (cx N ⁻¹' V)) - mu.real (cx N ⁻¹' U) * mu.real (cx N ⁻¹' V)| ≤
      4 * (1 - (1 / 2) ^ N) ^ (γ.g.norm - 2 * r) := by
  have e : (fun x : Xs => γ • x) ⁻¹' (cx N ⁻¹' V) = cx N ⁻¹' (am γ N ⁻¹' V) := by
    ext x; simp only [mem_preimage, h x]
  have hV' := meas_am γ N hV
  have h1 := nu_free N r γ.g⁻¹ hU hV' dU (fun x y hxy => dV _ _ fun v hv => by
    change ac N γ.h (x (γ.g⁻¹ * v)) = ac N γ.h (y (γ.g⁻¹ * v)); rw [hxy v hv])
  rw [FreeGroup.norm_inv_eq] at h1
  rw [← mu_inv γ (meas_cx N hV), e, ← preimage_inter, mu_cx (hU.inter hV'), mu_cx hU, mu_cx hV']
  exact h1

lemma mix_high {M n r} (hMn : M ≤ n) {U V : Set (FF → Sn M)} (hU : MeasurableSet U) (hV : MeasurableSet V) (dU : Dep r U)
    (dV : Dep r V) (γ : Grp) (h : ∀ i, n < i → γ.h i = 0) (hn : γ.h n ≠ 0) :
    |mu.real (cx M ⁻¹' U ∩ (γ • ·) ⁻¹' (cx M ⁻¹' V)) - mu.real (cx M ⁻¹' U) * mu.real (cx M ⁻¹' V)| ≤
      4 * ((ball r).card + 1) * (1 / 2) ^ n := by
  obtain ⟨a1, a2, a3⟩ := lift hMn le_rfl hU dU
  obtain ⟨b1, b2, b3⟩ := lift hMn le_rfl hV dV
  have eU : cx n ⁻¹' (vm (dnn M n) ⁻¹' U) = cx (n + 1) ⁻¹' ((fun x v => pj n (x v)) ⁻¹' (vm (dnn M n) ⁻¹' U)) := by
    ext x
    have : (fun v => pj n (cx (n + 1) x v)) = cx n x := funext fun v => cx_pj n x v
    simp only [mem_preimage, this]
  have key : ∀ (x : Xs) v, cx n (γ • x) v = ac n γ.h ((toSt n (cx (n + 1) x (γ.g⁻¹ * v))).z (γ.h n)) := by
    intro x v
    set m := max (n + 1) (bb γ.h)
    rw [cx_smul γ x (n.le_succ.trans (le_max_left (n + 1) (bb γ.h))) (le_max_right _ _),
      ← dnn_dnn n.le_succ (le_max_left (n + 1) (bb γ.h)), dnn_ac (le_max_left (n + 1) (bb γ.h)) (fun i hi => h i hi),
      cx_dnn (le_max_left _ _), dnn_succ le_rfl, dnn_self, pj_ac]
  set V' : Set (FF → Sn n) := am γ n ⁻¹' (vm (dnn M n) ⁻¹' V)
  have hV' : MeasurableSet V' := meas_am γ n b1
  have eV : (fun x : Xs => γ • x) ⁻¹' (cx n ⁻¹' (vm (dnn M n) ⁻¹' V)) =
      cx (n + 1) ⁻¹' ((fun x v => (toSt n (x v)).z (γ.h n)) ⁻¹' V') := by
    ext x
    have : cx n (γ • x) = am γ n fun v => (toSt n (cx (n + 1) x v)).z (γ.h n) := funext fun v => key x v
    simp only [mem_preimage, this, V']
  have h1 := nu_high n r (γ.h n) hn a1 hV' a2
  have c1 : MeasurableSet ((fun (x : FF → Sn (n + 1)) v => pj n (x v)) ⁻¹' (vm (dnn M n) ⁻¹' U)) := measurable_vmap (pj n) a1
  have c2 : MeasurableSet ((fun (x : FF → Sn (n + 1)) v => (toSt n (x v)).z (γ.h n)) ⁻¹' V') :=
    measurable_vmap (fun s => (toSt n s).z (γ.h n)) hV'
  rw [← mu_inv γ (meas_cx M hV), a3, b3, eU, eV, ← preimage_inter, mu_cx (c1.inter c2), mu_cx c1, mu_cx c2]
  exact h1

lemma finite_low (N : ℕ) : {h : Π₀ i, KK i | ∀ i, N ≤ i → h i = 0}.Finite := by
  have : Function.Injective fun (h : {h : Π₀ i, KK i | ∀ i, N ≤ i → h i = 0}) (i : Fin N) => h.1 i := by
    rintro ⟨h, hh⟩ ⟨k, hk⟩ e
    refine Subtype.ext (DFinsupp.ext fun i => ?_)
    by_cases hi : i < N
    · exact congrFun e ⟨i, hi⟩
    · rw [hh i (by omega), hk i (by omega)]
  have := Finite.of_injective _ this
  exact Set.toFinite _

lemma mix_cyl {A B} (hA : A ∈ Cyl) (hB : B ∈ Cyl) :
    Tendsto (fun γ : Grp => mu.real (A ∩ (γ • ·) ⁻¹' B)) cofinite (𝓝 (mu.real A * mu.real B)) := by
  obtain ⟨M, r, U, V, hU, hV, dU, dV, rfl, rfl⟩ := common hA hB
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hMN, hN⟩ : ∃ N ≥ M, ∀ n ≥ N, 4 * ((ball r).card + 1 : ℝ) * (1 / 2) ^ n < ε := by
    have h1 : Tendsto (fun n : ℕ => 4 * ((ball r).card + 1 : ℝ) * (1 / 2) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)).const_mul (4 * ((ball r).card + 1 : ℝ))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually_lt_const hε)
    exact ⟨max M N, le_max_left _ _, fun n hn => hN n ((le_max_right _ _).trans hn)⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ l ≥ L, 4 * (1 - (1 / 2 : ℝ) ^ N) ^ (l - 2 * r) < ε := by
    have h0 : (0 : ℝ) < (1 / 2) ^ N := by positivity
    have h0' : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 : Tendsto (fun n : ℕ => 4 * (1 - (1 / 2 : ℝ) ^ N) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith : 1 - (1 / 2 : ℝ) ^ N < 1)).const_mul 4
    obtain ⟨L, hL⟩ := eventually_atTop.1 (h1.eventually_lt_const hε)
    exact ⟨L + 2 * r, fun l hl => hL _ (by omega)⟩
  rw [eventually_cofinite]
  refine ((finite_norm_le L).prod (finite_low N)).preimage (f := fun γ : Grp => (γ.g, γ.h))
    (fun a _ b _ hab => Grp.ext' (congrArg Prod.fst hab) (congrArg Prod.snd hab)) |>.subset ?_
  intro γ hγ
  by_contra hcon
  refine hγ ?_
  rw [Real.dist_eq]
  by_cases hlow : ∀ i, N ≤ i → γ.h i = 0
  · have hg : L ≤ γ.g.norm := by
      by_contra hlt
      exact hcon ⟨by simp only [mem_ofPred_eq]; omega, hlow⟩
    obtain ⟨a1, a2, a3⟩ := lift hMN le_rfl hU dU
    obtain ⟨b1, b2, b3⟩ := lift hMN le_rfl hV dV
    rw [a3, b3]
    have hx : ∀ x : Xs, cx N (γ • x) = am γ N (cx N x) := fun x => funext fun v => by
      rw [cx_smul γ x (le_max_left N (bb γ.h)) (le_max_right _ _), dnn_ac (le_max_left N (bb γ.h)) hlow, cx_dnn (le_max_left _ _)]; rfl
    exact (mix_free' a1 b1 a2 b2 γ hx).trans_lt (hL _ hg)
  · push Not at hlow
    obtain ⟨i0, hi0, hne⟩ := hlow
    obtain ⟨K, hK⟩ := exists_bb γ.h
    obtain ⟨n, hn1, hn2, hn3⟩ : ∃ n, N ≤ n ∧ γ.h n ≠ 0 ∧ ∀ i, n < i → γ.h i = 0 := by
      classical
      have hP : ∃ m ≤ K, N ≤ m ∧ γ.h m ≠ 0 := ⟨i0, by by_contra h; exact hne (hK i0 (by omega)), hi0, hne⟩
      obtain ⟨m, hm⟩ := hP
      have h1 := Nat.findGreatest_spec (P := fun m => N ≤ m ∧ γ.h m ≠ 0) hm.1 hm.2
      refine ⟨_, h1.1, h1.2, fun i hi => ?_⟩
      by_contra h
      have hiK : i ≤ K := by by_contra h'; exact h (hK i (by omega))
      exact Nat.findGreatest_is_greatest hi hiK ⟨h1.1.trans hi.le, h⟩
    exact (mix_high (hMN.trans hn1) hU hV dU dV γ hn3 hn2).trans_lt (hN n hn1)

end PopaMixing
