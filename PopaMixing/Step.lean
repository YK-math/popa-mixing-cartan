module

public import Mathlib
public import PopaMixing.Pairing

@[expose] public section

/-! One step of the recursion on the level of measures. -/
open MeasureTheory Set
open scoped ENNReal
namespace PopaMixing

variable {S : Type} {n : ℕ}

section mix
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Convex combination. -/
noncomputable def mixm (a : ℝ≥0∞) (μ ν : Measure X) : Measure X := a • μ + (1 - a) • ν

lemma mixm_apply (a : ℝ≥0∞) (μ ν : Measure X) (A : Set X) :
    mixm a μ ν A = a * μ A + (1 - a) * ν A := by simp [mixm]

lemma mixm_prob {a : ℝ≥0∞} (ha : a ≤ 1) (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (mixm a μ ν) :=
  ⟨by rw [mixm_apply]; simp [add_tsub_cancel_of_le ha]⟩
end mix

noncomputable def coin (a : ℝ≥0∞) : Measure Bool := mixm a (Measure.dirac true) (Measure.dirac false)

lemma coin_true (a) : coin a {true} = a := by simp [coin, mixm_apply]
lemma coin_false (a) : coin a {false} = 1 - a := by simp [coin, mixm_apply]
lemma coin_half (b : Bool) : coin (1 / 2) {b} = 1 / 2 := by
  cases b
  · rw [coin_false]; simp [ENNReal.one_sub_inv_two]
  · rw [coin_true]

noncomputable def unifDir (n : ℕ) : Measure (Dir n) := ProbabilityTheory.uniformOn univ

instance : IsProbabilityMeasure (unifDir n) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ univ_nonempty

/-- Random data at a coordinate: cut, direction, sign, fresh state, map. -/
abbrev Data (n : ℕ) (S : Type) := Bool × Dir n × Bool × S × (S → S)

variable [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

noncomputable def rho (n : ℕ) (δ : ℝ≥0∞) (p : Measure S) (L : S → Measure S) : Measure (Data n S) :=
  (coin δ).prod ((unifDir n).prod ((coin (1 / 2)).prod (p.prod (Measure.infinitePi L))))

section
variable {δ : ℝ≥0∞} (p : Measure S) (L : S → Measure S) [IsProbabilityMeasure p]
  [∀ s, IsProbabilityMeasure (L s)]

lemma coin_prob (h : δ ≤ 1) : IsProbabilityMeasure (coin δ) := mixm_prob h _ _
instance : IsProbabilityMeasure (coin (1 / 2)) := coin_prob (by simp)

lemma rho_prob (h : δ ≤ 1) : IsProbabilityMeasure (rho n δ p L) := by
  have := coin_prob h; unfold rho; infer_instance

omit [Finite S] [DiscreteMeasurableSpace S] in
lemma rho_rect (h : δ ≤ 1) (C : Set Bool) (T : Set (Dir n)) (B : Set Bool) (Z : Set S) (M : Set (S → S)) :
    rho n δ p L (C ×ˢ T ×ˢ B ×ˢ Z ×ˢ M) = coin δ C * (unifDir n T * (coin (1 / 2) B * (p Z *
      Measure.infinitePi L M))) := by
  have := coin_prob h
  simp only [rho, Measure.prod_prod]

noncomputable def eps (n : ℕ) (δ : ℝ≥0∞) (p : Measure S) (L : S → Measure S) :
    Measure (Option (KK n) → Data n S) := Measure.infinitePi fun _ => rho n δ p L

lemma eps_prob (h : δ ≤ 1) : IsProbabilityMeasure (eps n δ p L) := by
  have := rho_prob (n := n) p L h; unfold eps; infer_instance

lemma eps_box (h : δ ≤ 1) (t : KK n) (A : Set (Data n S)) (B : KK n → Set (Data n S)) :
    eps n δ p L {d | d none ∈ A ∧ ∀ j, rep t j = j → d (some j) ∈ B j} =
      rho n δ p L A * ∏ j, if rep t j = j then rho n δ p L (B j) else 1 := by
  classical
  have := rho_prob (n := n) p L h
  let T : Option (KK n) → Set (Data n S) := fun o => o.elim A fun j => if rep t j = j then B j else univ
  have : {d : Option (KK n) → Data n S | d none ∈ A ∧ ∀ j, rep t j = j → d (some j) ∈ B j}
      = Set.pi (Finset.univ : Finset (Option (KK n))) T := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_univ, mem_univ, forall_const, Option.forall, T,
      Option.elim]
    refine and_congr Iff.rfl (forall_congr' fun j => ?_)
    split_ifs with hj <;> simp [hj]
  rw [this, eps, Measure.infinitePi_pi _ fun i _ => .of_discrete, Fintype.prod_option]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [T, Option.elim]
  split_ifs <;> simp

/-- Fresh state from the data. -/
noncomputable def aSt (d : Option (KK n) → Data n S) : St n S :=
  St.init (d none).2.1 (fun j => (d (some j)).2.2.1) (fun j => (d (some j)).2.2.2.1)

noncomputable def mSt (d : Option (KK n) → Data n S) (s : St n S) : St n S :=
  St.move (fun j => (d (some j)).2.2.2.2) s

noncomputable def fSt (d : Option (KK n) → Data n S) (s : St n S) : St n S :=
  if (d none).1 then aSt d else mSt d s

lemma L_eval (x y : S) : Measure.infinitePi L {φ | φ x = y} = L x {y} := by
  have := (measurePreserving_eval_infinitePi L x).measure_preimage
    (MeasurableSet.of_discrete (s := {y})).nullMeasurableSet
  exact this

/-- Weight of a fresh state. -/
noncomputable def wInit (n : ℕ) (p : Measure S) (s : St n S) : ℝ≥0∞ :=
  unifDir n {u | u.1 = s.t} * ∏ j, if rep s.t j = j then (1 / 2) * p {s.z j} else 1

open Classical in
noncomputable def wMove (L : S → Measure S) (s s' : St n S) : ℝ≥0∞ :=
  if s.t = s'.t ∧ s.b = s'.b then ∏ j, if rep s.t j = j then L (s.z j) {s'.z j} else 1 else 0

lemma eps_init (h : δ ≤ 1) (C : Set Bool) (s : St n S) :
    eps n δ p L {d | (d none).1 ∈ C ∧ aSt d = s} = coin δ C * wInit n p s := by
  have e : {d : Option (KK n) → Data n S | (d none).1 ∈ C ∧ aSt d = s} =
      {d | d none ∈ (C ×ˢ {u : Dir n | u.1 = s.t} ×ˢ univ ×ˢ univ ×ˢ univ : Set (Data n S)) ∧
        ∀ j, rep s.t j = j → d (some j) ∈ (univ ×ˢ univ ×ˢ {s.b j} ×ˢ {s.z j} ×ˢ univ : Set (Data n S))} := by
    ext d
    simp only [aSt, Set.mem_ofPred_eq, St.init_eq_iff, mem_prod, mem_univ, and_true, true_and, mem_singleton_iff, and_assoc]
  have hc := coin_prob h
  rw [e, eps_box p L h, rho_rect p L h, wInit]
  simp only [rho_rect p L h, coin_half, measure_univ, mul_one, one_mul, mul_assoc]

lemma eps_move (h : δ ≤ 1) (C : Set Bool) (s s' : St n S) :
    eps n δ p L {d | (d none).1 ∈ C ∧ mSt d s = s'} = coin δ C * wMove L s s' := by
  have hc := coin_prob h
  by_cases h1 : s.t = s'.t ∧ s.b = s'.b
  · have e : {d : Option (KK n) → Data n S | (d none).1 ∈ C ∧ mSt d s = s'} =
        {d | d none ∈ (C ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ univ : Set (Data n S)) ∧
          ∀ j, rep s.t j = j → d (some j) ∈
            (univ ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ {φ | φ (s.z j) = s'.z j} : Set (Data n S))} := by
      ext d
      simp only [mSt, Set.mem_ofPred_eq, St.move_eq_iff, mem_prod, mem_univ, and_true, true_and, h1]
    rw [e, eps_box p L h, rho_rect p L h, wMove, if_pos h1]
    simp only [rho_rect p L h, L_eval, measure_univ, mul_one, one_mul]
  · have e : {d : Option (KK n) → Data n S | (d none).1 ∈ C ∧ mSt d s = s'} = ∅ := by
      ext d
      simp only [mSt, Set.mem_ofPred_eq, St.move_eq_iff, h1, false_and, and_false, mem_empty_iff_false]
    rw [e, wMove, if_neg h1]; simp

/-- Initial law and residual kernel at the next level. -/
noncomputable def piNext (n : ℕ) (p : Measure S) (L : S → Measure S) : Measure (St n S) := (eps n 1 p L).map aSt
noncomputable def RNext (p : Measure S) (L : S → Measure S) (s : St n S) : Measure (St n S) := (eps n 0 p L).map (mSt · s)

instance instDisc : DiscreteMeasurableSpace (Option (KK n) → Data n S) := inferInstance

lemma piNext_apply (s : St n S) : piNext n p L {s} = wInit n p s := by
  have h := eps_init p L (le_refl 1) univ s
  have hc := coin_prob (le_refl 1)
  rw [measure_univ, one_mul] at h
  rw [piNext, Measure.map_apply .of_discrete .of_discrete, ← h]
  congr 1; ext d; simp

lemma RNext_apply (s s' : St n S) : RNext p L s {s'} = wMove L s s' := by
  have h := eps_move p L zero_le_one univ s s'
  have hc := coin_prob zero_le_one
  rw [measure_univ, one_mul] at h
  rw [RNext, Measure.map_apply .of_discrete .of_discrete, ← h]
  congr 1; ext d; simp

instance : IsProbabilityMeasure (piNext n p L) := by
  have := eps_prob (n := n) p L (le_refl 1)
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
instance (s : St n S) : IsProbabilityMeasure (RNext p L s) := by
  have := eps_prob (n := n) p L zero_le_one
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance

lemma map_aSt (h : δ ≤ 1) : (eps n δ p L).map aSt = piNext n p L := by
  refine Measure.ext_of_singleton fun s => ?_
  have hc := coin_prob h
  rw [piNext_apply, Measure.map_apply .of_discrete .of_discrete]
  have h := eps_init p L h univ s
  rw [measure_univ, one_mul] at h
  rw [← h]; congr 1; ext d; simp

lemma map_fSt (h : δ ≤ 1) (s : St n S) :
    (eps n δ p L).map (fSt · s) = mixm δ (piNext n p L) (RNext p L s) := by
  refine Measure.ext_of_singleton fun s' => ?_
  rw [mixm_apply, piNext_apply, RNext_apply, Measure.map_apply .of_discrete .of_discrete]
  have e : (fun d : Option (KK n) → Data n S => fSt d s) ⁻¹' {s'} =
      {d | (d none).1 ∈ ({true} : Set Bool) ∧ aSt d = s'} ∪ {d | (d none).1 ∈ ({false} : Set Bool) ∧ mSt d s = s'} := by
    ext d; cases hd : (d none).1 <;> simp [fSt, hd]
  rw [e, measure_union _ .of_discrete, eps_init p L h, eps_move p L h, coin_true, coin_false]
  rw [Set.disjoint_left]; rintro d ⟨h1, -⟩ ⟨h2, -⟩
  simp_all

lemma piNext_rev (hrev : ∀ s s', p {s} * L s {s'} = p {s'} * L s' {s}) (s s' : St n S) :
    piNext n p L {s} * RNext p L s {s'} = piNext n p L {s'} * RNext p L s' {s} := by
  rw [piNext_apply, piNext_apply, RNext_apply, RNext_apply, wMove, wMove]
  by_cases h : s.t = s'.t ∧ s.b = s'.b
  · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩, wInit, wInit, h.1, mul_assoc, mul_assoc,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · rw [mul_assoc, mul_assoc, hrev]
    · rfl
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1.symm, h'.2.symm⟩]; simp

lemma piNext_act (c : KK n) (σ : S → S) (hp : ∀ s, p {σ s} = p {s}) (s : St n S) :
    piNext n p L {s.act c σ} = piNext n p L {s} := by
  rw [piNext_apply, piNext_apply, wInit, wInit]
  congr 1
  simp only [St.act, hp]
  exact prod_rep_shift s.ht c (fun j => 1 / 2 * p {s.z j}) fun j => by rw [s.hz]

lemma RNext_act (c : KK n) (σ : S → S) (hL : ∀ s s', L (σ s) {σ s'} = L s {s'}) (s s' : St n S) :
    RNext p L (s.act c σ) {s'.act c σ} = RNext p L s {s'} := by
  rw [RNext_apply, RNext_apply, wMove, wMove]
  have : ((s.act c σ).t = (s'.act c σ).t ∧ (s.act c σ).b = (s'.act c σ).b) ↔ s.t = s'.t ∧ s.b = s'.b := by
    refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
    · ext1 j; have := congrFun h (j + c); simpa [St.act, kk_add_cancel] using this
    · simp only [St.act, h]
  by_cases h : s.t = s'.t ∧ s.b = s'.b
  · rw [if_pos (this.2 h), if_pos h]
    simp only [St.act, hL]
    refine prod_rep_shift s.ht c (fun j => L (s.z j) {s'.z j}) fun j => ?_
    rw [s.hz]; congr 2; rw [h.1, s'.hz]
  · rw [if_neg (this.not.2 h), if_neg h]

end

/-- All the data of one level. `A i = KK i` are the groups. -/
structure Level where
  S : Type
  [fin : Finite S]
  [ms : MeasurableSpace S]
  [disc : DiscreteMeasurableSpace S]
  p : Measure S
  [prob : IsProbabilityMeasure p]
  R : S → Measure S
  [probR : ∀ s, IsProbabilityMeasure (R s)]
  rev : ∀ s s', p {s} * R s {s'} = p {s'} * R s' {s}
  act : (∀ i, KK i) → S → S
  act_zero : ∀ s, act 0 s = s
  act_add : ∀ h k s, act (h + k) s = act h (act k s)
  act_p : ∀ h s, p {act h s} = p {s}
  act_R : ∀ h s s', R (act h s) {act h s'} = R s {s'}

attribute [instance] Level.fin Level.ms Level.disc Level.prob Level.probR

/-- The kernel `aΠ + (1-a)R`. -/
noncomputable def Level.K (A : Level) (a : ℝ≥0∞) (s : A.S) : Measure A.S := mixm a A.p (A.R s)

lemma Level.K_prob (A : Level) {a : ℝ≥0∞} (ha : a ≤ 1) (s) : IsProbabilityMeasure (A.K a s) :=
  mixm_prob ha _ _

lemma Level.K_rev (A : Level) (a : ℝ≥0∞) (s s') : A.p {s} * A.K a s {s'} = A.p {s'} * A.K a s' {s} := by
  simp only [Level.K, mixm_apply, mul_add]
  congr 1
  · ring
  · rw [mul_left_comm, A.rev, mul_left_comm]

lemma Level.K_act (A : Level) (a : ℝ≥0∞) (h s s') : A.K a (A.act h s) {A.act h s'} = A.K a s {s'} := by
  simp only [Level.K, mixm_apply, A.act_p, A.act_R]

/-- The next level, with parameter `a ≤ 1`. -/
noncomputable def Level.next (n : ℕ) (A : Level) (a : ℝ≥0∞) (ha : a ≤ 1) : Level :=
  have := A.K_prob ha
  { S := St n A.S
    p := piNext n A.p (A.K a)
    R := RNext A.p (A.K a)
    rev := piNext_rev _ _ (A.K_rev a)
    act := fun h s => s.act (h n) (A.act h)
    act_zero := fun s => by
      refine St.ext rfl ?_ ?_ <;> ext1 j <;> simp [St.act, A.act_zero]
    act_add := fun h k s => by
      refine St.ext rfl ?_ ?_ <;> ext1 j <;> simp [St.act, A.act_add, add_assoc]
    act_p := fun h s => piNext_act _ _ _ _ (A.act_p h) s
    act_R := fun h s s' => RNext_act _ _ _ _ (A.K_act a h) s s' }

end PopaMixing
