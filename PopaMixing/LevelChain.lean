module

public import Mathlib
public import PopaMixing.MarkovChain
public import PopaMixing.Independence
public import PopaMixing.Step

@[expose] public section

/-! The chains at each level, and the two mixing estimates. -/
open MeasureTheory Set
open scoped ENNReal
namespace PopaMixing

section generic
variable {S : Type} [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  (δ : ℝ≥0∞) (p : Measure S) (R : S → Measure S) [IsProbabilityMeasure p]
  [∀ s, IsProbabilityMeasure (R s)]

noncomputable def e0 : Measure (Bool × S × (S → S)) := (coin δ).prod (p.prod (Measure.infinitePi R))

def f0 (d : Bool × S × (S → S)) (s : S) : S := if d.1 then d.2.1 else d.2.2 s

/-- The tree chain with initial law `p` and kernel `δ p + (1-δ) R`. -/
noncomputable def chain : Measure (FF → S) :=
  (Measure.infinitePi fun _ : FF => e0 δ p R).map (run (fun d => d.2.1) f0)

variable {δ}

lemma e0_prob (h : δ ≤ 1) : IsProbabilityMeasure (e0 δ p R) := by
  have := coin_prob h; unfold e0; infer_instance

lemma chain_prob (h : δ ≤ 1) : IsProbabilityMeasure (chain δ p R) := by
  have := e0_prob p R h
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_run .of_discrete fun _ => .of_discrete).aemeasurable).2 inferInstance

lemma isChain_chain (h : δ ≤ 1) : IsChain (chain δ p R) p (fun s => mixm δ p (R s)) := by
  have := e0_prob p R h
  have hc := coin_prob h
  have h1 := isChain_run (e0 δ p R) (a := fun d => d.2.1) (f := f0) .of_discrete fun _ => .of_discrete
  have a1 : (e0 δ p R).map (fun d => d.2.1) = p := by
    refine Measure.ext_of_singleton fun s => ?_
    have : (fun d : Bool × S × (S → S) => d.2.1) ⁻¹' {s} = univ ×ˢ {s} ×ˢ univ := by ext; simp
    rw [Measure.map_apply .of_discrete .of_discrete, this, e0, Measure.prod_prod, Measure.prod_prod,
      measure_univ, measure_univ, one_mul, mul_one]
  have a2 : ∀ s, (e0 δ p R).map (f0 · s) = mixm δ p (R s) := by
    intro s
    refine Measure.ext_of_singleton fun s' => ?_
    have e : (fun d : Bool × S × (S → S) => f0 d s) ⁻¹' {s'} =
        ({true} ×ˢ {s'} ×ˢ univ) ∪ ({false} ×ˢ univ ×ˢ {φ | φ s = s'}) := by
      ext ⟨b, x, y⟩; cases b <;> simp [f0]
    rw [Measure.map_apply .of_discrete .of_discrete, e, measure_union _ .of_discrete, e0,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, L_eval, coin_true,
      coin_false, mixm_apply]
    · simp
    · rw [Set.disjoint_left]; rintro ⟨b, x, y⟩ h1 h2; simp_all
  rw [a1] at h1
  simp only [a2] at h1
  exact h1

lemma run_congr {E : Type*} [MeasurableSpace E] (a : E → S) (f : E → S → S) {T : Finset FF} (hT : ParClosed T)
    {e e' : FF → E} (h : ∀ v ∈ T, e v = e' v) : ∀ v ∈ T, run a f e v = run a f e' v := by
  intro v
  induction v using tree_induction with
  | h1 => intro _; rw [run_one, run_one, h 1 hT.1]
  | h v hv ih => intro hvT; rw [run_ne _ _ _ hv, run_ne _ _ _ hv, h v hvT, ih (hT.2 v hvT)]

/-- Mixing in the direction of the free group. -/
lemma chain_mix_free (h : δ ≤ 1) (r : ℕ) (g : FF) {U V : Set (FF → S)}
    (hUm : MeasurableSet U) (hVm : MeasurableSet V)
    (hU : ∀ x y : FF → S, (∀ v ∈ ball r, x v = y v) → (x ∈ U ↔ y ∈ U))
    (hV : ∀ x y : FF → S, (∀ b ∈ ball r, x (g * b) = y (g * b)) → (x ∈ V ↔ y ∈ V)) :
    |(chain δ p R).real (U ∩ V) - (chain δ p R).real U * (chain δ p R).real V| ≤
      4 * (1 - δ.toReal) ^ (g.norm - 2 * r) := by
  classical
  have := e0_prob p R h
  have hc := coin_prob h
  obtain ⟨s0⟩ : Nonempty S := nonempty_of_isProbabilityMeasure p
  let d0 : Bool × S × (S → S) := (false, s0, id)
  let X : (FF → Bool × S × (S → S)) → FF → S := run (fun d => d.2.1) f0
  have hX : Measurable X := measurable_run .of_discrete fun _ => .of_discrete
  let I : Finset FF := (Finset.Ico r (g.norm - r)).image fun i => par^[i] g
  let G : Set (FF → Bool × S × (S → S)) := {ω | ∃ w ∈ I, (ω w).1 = true}
  have hm : ∀ W : Set (FF → S), MeasurableSet W → (chain δ p R).real W =
      (Measure.infinitePi fun _ : FF => e0 δ p R).real (X ⁻¹' W) := fun W hW => by
    rw [chain, map_measureReal_apply hX hW]
  rw [hm _ (hUm.inter hVm), hm _ hUm, hm _ hVm, preimage_inter]
  refine (decouple (e0 δ p R) d0 (↑(ball r) : Set FF) (G := G) (hX hUm) (hX hVm) ?_ ?_).trans ?_
  · intro ω _
    refine hU _ _ fun v hv => ?_
    refine run_congr _ _ (parClosed_ball r) (fun u hu => ?_) v hv
    rw [mask_not_mem]; simpa using hu
  · rintro ω ⟨w, hw, hcut⟩
    simp only [I, Finset.mem_image, Finset.mem_Ico] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    set w := par^[i] g with hwd
    have hwn : r < w.norm := by rw [hwd, norm_iter]; omega
    have key : ∀ k v, par^[k] v = w → X ω v = X (mask d0 (↑(ball r) : Set FF) ω) v := by
      have aux : ∀ v : FF, r < v.norm → v ≠ 1 ∧ mask d0 (↑(ball r) : Set FF) ω v = ω v := by
        intro v hv
        refine ⟨fun h0 => by simp [h0] at hv, mask_not_mem (by simpa using hv)⟩
      intro k
      induction k with
      | zero =>
        rintro v h0
        have h0 : v = w := h0
        subst h0
        obtain ⟨h1, h2⟩ := aux w hwn
        simp only [X]
        rw [run_ne _ _ _ h1, run_ne _ _ _ h1, h2, f0, f0, if_pos hcut, if_pos hcut]
      | succ k ih =>
        intro v hv
        have hn := (show Anc w v from ⟨k + 1, hv⟩).norm_le
        obtain ⟨h1, h2⟩ := aux v (by omega)
        have := ih (par v) (by simpa using hv)
        simp only [X] at this ⊢
        rw [run_ne _ _ _ h1, run_ne _ _ _ h1, h2, this]
    refine hV _ _ fun b hb => ?_
    obtain ⟨k, hk⟩ := anc_near g b i (by rw [mem_ball] at hb; omega)
    exact key k _ hk
  · refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by norm_num)
    have : Gᶜ = Set.pi I fun _ => ({false} ×ˢ univ : Set (Bool × S × (S → S))) := by
      ext ω; simp only [G, mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, Set.mem_pi, mem_prod,
        mem_singleton_iff, mem_univ, and_true, Bool.not_eq_true, Finset.mem_coe]
    have hcard : I.card = g.norm - 2 * r := by
      rw [Finset.card_image_of_injOn, Nat.card_Ico]
      · omega
      · intro i hi j hj hij
        simp only [Finset.coe_Ico, mem_Ico] at hi hj
        have := congrArg FreeGroup.norm hij
        simp only [norm_iter] at this; omega
    rw [this, Measure.real, Measure.infinitePi_pi _ fun _ _ => .of_discrete, Finset.prod_const, hcard,
      e0, Measure.prod_prod, coin_false, measure_univ, mul_one, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le h (by simp), ENNReal.toReal_one]

end generic

section step
variable {S : Type} [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S] {n : ℕ}
  {δ : ℝ≥0∞} (p : Measure S) (L : S → Measure S) [IsProbabilityMeasure p]
  [∀ s, IsProbabilityMeasure (L s)]

noncomputable def XX (ω : FF → Option (KK n) → Data n S) : FF → St n S := run aSt fSt ω

lemma measurable_XX : Measurable (XX (S := S) (n := n)) :=
  measurable_run .of_discrete fun _ => .of_discrete

lemma chain_next (h : δ ≤ 1) : chain δ (piNext n p L) (RNext p L) =
    (Measure.infinitePi fun _ : FF => eps n δ p L).map XX := by
  have := eps_prob (n := n) p L h
  have := chain_prob (piNext n p L) (RNext p L) h
  have : IsProbabilityMeasure ((Measure.infinitePi fun _ : FF => eps n δ p L).map XX) :=
    (Measure.isProbabilityMeasure_map_iff measurable_XX.aemeasurable).2 inferInstance
  have h1 := isChain_run (eps n δ p L) (a := aSt) (f := fSt) .of_discrete fun _ => .of_discrete
  rw [map_aSt p L h] at h1
  simp only [map_fSt p L h] at h1
  exact (isChain_chain _ _ h).unique h1

lemma eps_cut (h : δ ≤ 1) : eps n δ p L {d | (d none).1 = true} = δ := by
  have hc := coin_prob h
  have hr := rho_prob (n := n) p L h
  have := (measurePreserving_eval_infinitePi (fun _ : Option (KK n) => rho n δ p L) none).measure_preimage
    (MeasurableSet.of_discrete (s := ({true} ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ univ : Set (Data n S)))).nullMeasurableSet
  · rw [rho_rect p L h, coin_true] at this
    simp only [measure_univ, mul_one] at this
    refine Eq.trans ?_ this
    unfold eps; congr 1; ext d; simp

lemma eps_dir (h : δ ≤ 1) (c : KK n) :
    eps n δ p L {d | (d none).2.1.1 = c} = unifDir n {u | u.1 = c} := by
  have hc := coin_prob h
  have hr := rho_prob (n := n) p L h
  have := (measurePreserving_eval_infinitePi (fun _ : Option (KK n) => rho n δ p L) none).measure_preimage
    (MeasurableSet.of_discrete (s := (univ ×ˢ {u : Dir n | u.1 = c} ×ˢ univ ×ˢ univ ×ˢ univ : Set (Data n S)))).nullMeasurableSet
  · rw [rho_rect p L h] at this
    simp only [measure_univ, mul_one, one_mul] at this
    refine Eq.trans ?_ this
    unfold eps; congr 1; ext d; simp

/-- Direction and signs rarely change along the tree. -/
lemma chain_edges (h : δ ≤ 1) (v : FF) :
    chain δ (piNext n p L) (RNext p L) {x | ¬ ((x v).t = (x 1).t ∧ (x v).b = (x 1).b)} ≤ v.norm * δ := by
  have := eps_prob (n := n) p L h
  have hms : ∀ v : FF, MeasurableSet {x : FF → St n S | ¬ ((x v).t = (x 1).t ∧ (x v).b = (x 1).b)} := by
    intro v
    have hp : Measurable fun x : FF → St n S => (x v, x 1) :=
      (measurable_pi_apply v).prodMk (measurable_pi_apply (1 : FF))
    exact hp (MeasurableSet.of_discrete (s := {q : St n S × St n S | ¬ (q.1.t = q.2.t ∧ q.1.b = q.2.b)}))
  rw [chain_next p L h, Measure.map_apply measurable_XX (hms v)]
  induction hn : v.norm generalizing v with
  | zero => rw [FreeGroup.norm_eq_zero.1 hn]; simp
  | succ k ih =>
    have hv : v ≠ 1 := by rintro rfl; simp at hn
    have hk := ih (par v) (by rw [norm_par]; omega)
    have hsub : (XX ⁻¹' {x : FF → St n S | ¬ ((x v).t = (x 1).t ∧ (x v).b = (x 1).b)}) ⊆
        (XX ⁻¹' {x : FF → St n S | ¬ ((x (par v)).t = (x 1).t ∧ (x (par v)).b = (x 1).b)}) ∪
        (fun ω : FF → Option (KK n) → Data n S => ω v) ⁻¹' {d | (d none).1 = true} := by
      intro ω hω
      by_cases hc : ((ω v) none).1 = true
      · exact Or.inr hc
      · left
        simp only [mem_preimage, Set.mem_ofPred_eq, XX] at hω ⊢
        rwa [run_ne _ _ _ hv, fSt, if_neg hc] at hω
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    push_cast; rw [add_mul, one_mul]
    refine add_le_add hk (le_of_eq ?_)
    rw [(measurePreserving_eval_infinitePi (fun _ : FF => eps n δ p L) v).measure_preimage
      MeasurableSet.of_discrete.nullMeasurableSet, eps_cut p L h]

/-- Mixing in the direction of a high translation, uniformly in the free group variable. -/
lemma chain_mix_high (h : δ ≤ 1) (r : ℕ) (c : KK n) (hc0 : c ≠ 0) {U V : Set (FF → S)}
    (hUm : MeasurableSet U) (hVm : MeasurableSet V)
    (hU : ∀ x y : FF → S, (∀ v ∈ ball r, x v = y v) → (x ∈ U ↔ y ∈ U)) :
    |(chain δ (piNext n p L) (RNext p L)).real ((fun x v => (x v).z 0) ⁻¹' U ∩ (fun x v => (x v).z c) ⁻¹' V)
      - (chain δ (piNext n p L) (RNext p L)).real ((fun x v => (x v).z 0) ⁻¹' U) *
        (chain δ (piNext n p L) (RNext p L)).real ((fun x v => (x v).z c) ⁻¹' V)| ≤
      4 * ((ball r).card * δ + unifDir n {u | u.1 = c}).toReal := by
  classical
  have hE := eps_prob (n := n) p L h
  have hrho := rho_prob (n := n) p L h
  obtain ⟨s0⟩ : Nonempty S := nonempty_of_isProbabilityMeasure p
  obtain ⟨t0⟩ : Nonempty (Dir n) := inferInstance
  let d0 : Data n S := (false, t0, false, s0, id)
  let cu : (FF × Option (KK n) → Data n S) → FF → Option (KK n) → Data n S := fun ω v o => ω (v, o)
  have hcu : Measurable cu := by fun_prop
  have hcurry : (Measure.infinitePi fun _ : FF × Option (KK n) => rho n δ p L).map cu =
      Measure.infinitePi fun _ : FF => eps n δ p L :=
    Measure.infinitePi_map_curry (fun (_ : FF) (_ : Option (KK n)) => rho n δ p L)
  have hz : ∀ j, Measurable fun (x : FF → St n S) v => (x v).z j := fun j =>
    measurable_pi_iff.2 fun v => (Measurable.of_discrete (f := fun s : St n S => s.z j)).comp (measurable_pi_apply v)
  have hY : Measurable (XX ∘ cu) := measurable_XX.comp hcu
  have hm : ∀ W : Set (FF → St n S), MeasurableSet W → (chain δ (piNext n p L) (RNext p L)).real W =
      (Measure.infinitePi fun _ : FF × Option (KK n) => rho n δ p L).real ((XX ∘ cu) ⁻¹' W) := fun W hW => by
    rw [chain_next p L h, ← hcurry, Measure.map_map measurable_XX hcu, map_measureReal_apply hY hW]
  rw [hm _ ((hz 0 hUm).inter (hz c hVm)), hm _ (hz 0 hUm), hm _ (hz c hVm), preimage_inter]
  let G : Set (FF × Option (KK n) → Data n S) :=
    {ω | (∀ v ∈ ball r, v ≠ 1 → (ω (v, none)).1 = false) ∧ (ω (1, none)).2.1.1 ≠ c}
  let A : Set (FF × Option (KK n)) := {q | q.1 ∈ ball r ∧ q.2 = some 0}
  refine (decouple (rho n δ p L) d0 A (G := G) (hY (hz 0 hUm)) (hY (hz c hVm)) ?_ ?_).trans ?_
  · rintro ω ⟨hG, -⟩
    refine hU _ _ fun v => ?_
    have m1 : ∀ v ∈ ball r, mask d0 Aᶜ ω (v, some 0) = ω (v, some 0) := fun v hv =>
      mask_not_mem (by simpa [A] using hv)
    have m2 : ∀ v, mask d0 Aᶜ ω (v, none) = d0 := fun v => mask_mem (by simp [A])
    induction v using tree_induction with
    | h1 =>
      intro h1
      simp only [Function.comp, XX, run_one, aSt, St.init, rep_zero, cu, m1 1 h1]
    | h v hv ih =>
      intro hvT
      have := ih ((parClosed_ball r).2 v hvT)
      simp only [Function.comp, XX] at this ⊢
      rw [run_ne _ _ _ hv, run_ne _ _ _ hv]
      have c1 : (cu ω v none).1 = false := hG v hvT hv
      have c2 : (cu (mask d0 Aᶜ ω) v none).1 = false := by simp only [cu, m2]; rfl
      rw [fSt, fSt, c1, c2]
      simp only [Bool.false_eq_true, if_false, mSt, St.move, rep_zero]
      rw [this]; simp only [cu, m1 v hvT]
  · rintro ω ⟨hG, hGc⟩
    have m1 : ∀ v j, (v, some j) ∉ A → mask d0 A ω (v, some j) = ω (v, some j) := fun v j hv =>
      mask_not_mem hv
    have m2 : ∀ v, mask d0 A ω (v, none) = ω (v, none) := fun v => mask_not_mem (by simp [A])
    let t1 : KK n := (ω (1, none)).2.1.1
    let x := XX (cu ω)
    let y := XX (cu (mask d0 A ω))
    have key : ∀ v, (x v).t = (y v).t ∧ (((x v).t = t1 ∧ ∀ j, j ≠ 0 → j ≠ t1 → (x v).z j = (y v).z j) ∨
        (v ∉ ball r ∧ ∀ j, (x v).z j = (y v).z j)) := by
      intro v
      induction v using tree_induction with
      | h1 =>
        simp only [x, y, XX, run_one, aSt, St.init, cu, m2, true_and]
        left
        refine ⟨rfl, fun j h0 h1 => ?_⟩
        rw [m1 _ _ fun hA => rep_ne_zero h0 h1 (by simpa [A] using hA)]
      | h v hv ih =>
        obtain ⟨ht, ih⟩ := ih
        have ex : x v = fSt (cu ω v) (x (par v)) := run_ne _ _ _ hv
        have ey : y v = fSt (cu (mask d0 A ω) v) (y (par v)) := run_ne _ _ _ hv
        have hcc : (cu (mask d0 A ω) v none) = cu ω v none := m2 v
        by_cases hcut : (cu ω v none).1 = true
        · have hvb : v ∉ ball r := fun hb => by
            have := hG v hb hv
            simp only [cu] at hcut; rw [this] at hcut; simp at hcut
          have mm : ∀ j, cu (mask d0 A ω) v (some j) = cu ω v (some j) := fun j =>
            m1 v j fun hA => hvb hA.1
          rw [ex, ey, fSt, fSt, hcc, if_pos hcut, if_pos hcut]
          simp only [aSt, hcc, mm, St.init, true_and]
          exact Or.inr ⟨hvb, fun _ => trivial⟩
        · rw [ex, ey, fSt, fSt, hcc, if_neg hcut, if_neg hcut]
          simp only [mSt, St.move]
          refine ⟨ht, ?_⟩
          rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; refine ⟨h1, fun j j0 j1 => ?_⟩
            rw [← ht, h1, h2 j j0 j1]
            simp only [cu]
            rw [m1 _ _ fun hA => rep_ne_zero j0 j1 (by simpa [A] using hA.2)]
          · right
            have hvb : v ∉ ball r := fun hb => h1 ((parClosed_ball r).2 v hb)
            refine ⟨hvb, fun j => ?_⟩
            rw [← ht, h2 j]
            simp only [cu]
            rw [m1 _ _ fun hA => hvb hA.1]
    have : (fun v => (x v).z c) = fun v => (y v).z c := by
      ext1 v
      rcases (key v).2 with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact h2 c hc0 (Ne.symm hGc)
      · exact h2 c
    change (fun v => (x v).z c) ∈ V ↔ (fun v => (y v).z c) ∈ V
    rw [this]
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine ENNReal.toReal_mono ?_ ?_
    · have : δ ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
      exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) this, measure_ne_top _ _⟩
    · let G' : Set (FF → Option (KK n) → Data n S) :=
        (⋃ v ∈ ball r, (fun ω => ω v) ⁻¹' {d | (d none).1 = true}) ∪ (fun ω => ω 1) ⁻¹' {d | (d none).2.1.1 = c}
      have hsub : Gᶜ ⊆ cu ⁻¹' G' := by
        intro ω hω
        by_contra hcon
        apply hω
        simp only [G', mem_preimage, mem_union, mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hcon
        refine ⟨fun v hv _ => ?_, hcon.2⟩
        simpa [cu] using hcon.1 v hv
      have hG'm : MeasurableSet G' := by
        refine (Finset.measurableSet_biUnion _ fun v _ => ?_).union ?_ <;>
        exact measurable_pi_apply _ .of_discrete
      refine (measure_mono hsub).trans ?_
      rw [← Measure.map_apply hcu hG'm, hcurry]
      refine (measure_union_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
      · refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
        rw [Finset.sum_congr rfl fun v _ => by
          rw [(measurePreserving_eval_infinitePi (fun _ : FF => eps n δ p L) v).measure_preimage
            MeasurableSet.of_discrete.nullMeasurableSet, eps_cut p L h]]
        simp
      · rw [(measurePreserving_eval_infinitePi (fun _ : FF => eps n δ p L) 1).measure_preimage
            MeasurableSet.of_discrete.nullMeasurableSet, eps_dir p L h]

/-- Projection to the previous level. -/
lemma chain_proj (h : δ ≤ 1) : (chain δ (piNext n p L) (RNext p L)).map (fun x v => (x v).z 0) = chain δ p L := by
  have hE := eps_prob (n := n) p L h
  have hc := coin_prob h
  have hz : Measurable fun (x : FF → St n S) v => (x v).z 0 :=
    measurable_pi_iff.2 fun v => (Measurable.of_discrete (f := fun s : St n S => s.z 0)).comp (measurable_pi_apply v)
  let a1 : (Option (KK n) → Data n S) → S := fun d => (d (some 0)).2.2.2.1
  let f1 : (Option (KK n) → Data n S) → S → S := fun d s =>
    if (d none).1 then a1 d else (d (some 0)).2.2.2.2 s
  have hm1 : Measurable (run a1 f1) := measurable_run .of_discrete fun _ => .of_discrete
  have e1 : (fun (x : FF → St n S) v => (x v).z 0) ∘ XX = run a1 f1 := by
    ext ω v
    simp only [Function.comp, XX]
    induction v using tree_induction with
    | h1 => rw [run_one, run_one]; simp [aSt, St.init, rep_zero, a1]
    | h v hv ih =>
      rw [run_ne _ _ _ hv, run_ne _ _ _ hv, ← ih, fSt]
      simp only [f1]
      split_ifs
      · simp [aSt, St.init, rep_zero, a1]
      · simp [mSt, St.move, rep_zero]
  have := chain_prob p L h
  have : IsProbabilityMeasure ((Measure.infinitePi fun _ : FF => eps n δ p L).map (run a1 f1)) :=
    (Measure.isProbabilityMeasure_map_iff hm1.aemeasurable).2 inferInstance
  rw [chain_next p L h, Measure.map_map hz measurable_XX, e1]
  have h1 := isChain_run (eps n δ p L) (a := a1) (f := f1) .of_discrete fun _ => .of_discrete
  have bx : ∀ (C : Set Bool) (Z : Set S) (M : Set (S → S)),
      eps n δ p L {d | (d none).1 ∈ C ∧ (d (some 0)).2.2.2.1 ∈ Z ∧ (d (some 0)).2.2.2.2 ∈ M} =
        coin δ C * (p Z * Measure.infinitePi L M) := by
    intro C Z M
    have := eps_box (n := n) p L h 0 (C ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ univ)
      (fun j => if j = 0 then univ ×ˢ univ ×ˢ univ ×ˢ Z ×ˢ M else univ)
    have hr := rho_prob (n := n) p L h
    rw [Finset.prod_eq_single 0 (fun j _ hj => by simp [hj]) (by simp), rho_rect p L h] at this
    simp only [rep_zero, if_true, rho_rect p L h, measure_univ, mul_one, one_mul] at this
    rw [← this]; congr 1; ext d
    simp only [Set.mem_ofPred_eq, mem_prod, mem_univ, and_true, true_and]
    refine and_congr Iff.rfl ⟨fun hd j _ => ?_, fun hd => ?_⟩
    · by_cases hj : j = 0
      · subst hj; simpa using hd
      · simp [hj]
    · simpa using hd 0 (rep_zero _)
  have a2 : (eps n δ p L).map a1 = p := by
    refine Measure.ext_of_singleton fun s => ?_
    rw [Measure.map_apply .of_discrete .of_discrete]
    have := bx univ {s} univ
    simp only [measure_univ, one_mul, mul_one] at this
    rw [← this]; congr 1; ext d; simp [a1]
  have a3 : ∀ s, (eps n δ p L).map (f1 · s) = mixm δ p (L s) := by
    intro s
    refine Measure.ext_of_singleton fun s' => ?_
    have u1 := bx {true} {s'} univ
    have u2 := bx {false} univ {φ | φ s = s'}
    simp only [measure_univ, one_mul, mul_one, coin_true, coin_false, L_eval] at u1 u2
    rw [Measure.map_apply .of_discrete .of_discrete, mixm_apply, ← u1, ← u2, ← measure_union _ .of_discrete]
    · congr 1; ext d; cases hd : (d none).1 <;> simp [f1, a1, hd]
    · rw [Set.disjoint_left]; rintro d ⟨h1, -⟩ ⟨h2, -⟩; simp_all
  rw [a2] at h1
  simp only [a3] at h1
  exact h1.unique (isChain_chain p L h)

end step

/-- Pointwise invariance. -/
lemma chain_act (A : Level) {δ : ℝ≥0∞} (hδ : δ ≤ 1) (h : ∀ i, KK i) :
    (chain δ A.p A.R).map (fun x v => A.act h (x v)) = chain δ A.p A.R := by
  have := chain_prob A.p A.R hδ
  have hm : Measurable fun (x : FF → A.S) v => A.act h (x v) :=
    measurable_pi_iff.2 fun v => (Measurable.of_discrete (f := A.act h)).comp (measurable_pi_apply v)
  have : IsProbabilityMeasure ((chain δ A.p A.R).map (fun x v => A.act h (x v))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hc := isChain_chain A.p A.R hδ
  refine IsChain.unique (fun T hT η => ?_) hc
  have inv : ∀ s, A.act h (A.act (-h) s) = s := fun s => by rw [← A.act_add]; simp [A.act_zero]
  have inv' : ∀ s, A.act (-h) (A.act h s) = s := fun s => by rw [← A.act_add]; simp [A.act_zero]
  rw [Measure.map_apply hm (measurableSet_cyl _ _)]
  have : (fun (x : FF → A.S) v => A.act h (x v)) ⁻¹' cyl T η = cyl T fun v => A.act (-h) (η v) := by
    ext x; simp only [mem_preimage, cyl, Set.mem_ofPred_eq]
    refine forall_congr' fun v => forall_congr' fun _ => ⟨fun h => by rw [← h, inv'], fun h => by rw [h, inv]⟩
  rw [this, hc T hT, A.act_p]
  congr 1
  exact Finset.prod_congr rfl fun v _ => by
    have := A.K_act δ (-h) (η (par v)) (η v)
    simpa only [Level.K] using this

end PopaMixing
