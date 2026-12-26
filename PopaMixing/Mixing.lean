module

public import Mathlib
public import PopaMixing.Space

@[expose] public section

/-! Mixing, freeness, ergodicity and absence of atoms. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace PopaMixing

lemma portman {X ι : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {l : Filter ι} (m : ι → Measure X)
    (hle : ∀ i, m i ≤ μ) {C : Set (Set X)} (hgen : mX = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    (huniv : univ ∈ C) (c : ℝ) (h : ∀ B ∈ C, Tendsto (fun i => (m i).real B) l (𝓝 (c * μ.real B)))
    {B : Set X} (hB : MeasurableSet B) : Tendsto (fun i => (m i).real B) l (𝓝 (c * μ.real B)) := by
  have hf : ∀ i, IsFiniteMeasure (m i) := fun i => isFiniteMeasure_of_le μ (hle i)
  induction B, hB using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp only [measureReal_empty, mul_zero]; exact tendsto_const_nhds
  | basic B hB => exact h B hB
  | compl B hB ih =>
    simp only [measureReal_compl hB, mul_sub]
    exact (h univ huniv).sub ih
  | iUnion f hd hm ih =>
    have key : ∀ ν : Measure X, IsFiniteMeasure ν → ν.real (⋃ i, f i) = ∑' i, ν.real (f i) := by
      intro ν _
      rw [measureReal_def, measure_iUnion hd hm, ENNReal.tsum_toReal_eq fun i => measure_ne_top _ _]; rfl
    simp only [key _ (hf _), key μ inferInstance, ← tsum_mul_left]
    refine tendsto_tsum_of_dominated_convergence (bound := fun i => μ.real (f i)) ?_ ih ?_
    · exact ENNReal.summable_toReal (by rw [← measure_iUnion hd hm]; exact measure_ne_top _ _)
    · refine Eventually.of_forall fun i k => ?_
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (hle i _)

/-- The action is mixing. -/
theorem mixing {A B : Set Xs} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun γ : Grp => mu.real (A ∩ (γ • ·) ⁻¹' B)) cofinite (𝓝 (mu.real A * mu.real B)) := by
  have hs : ∀ γ : Grp, Measurable fun x : Xs => γ • x := fun γ => measurable_const_smul γ
  have step : ∀ A ∈ Cyl, Tendsto (fun γ : Grp => mu.real (A ∩ (γ • ·) ⁻¹' B)) cofinite (𝓝 (mu.real A * mu.real B)) := by
    intro A hA
    have e : ∀ (γ : Grp) {B : Set Xs}, MeasurableSet B →
        ((mu.restrict A).map (γ • ·)).real B = mu.real (A ∩ (γ • ·) ⁻¹' B) := fun γ B hB => by
      rw [map_measureReal_apply (hs γ) hB, measureReal_restrict_apply (hs γ hB), inter_comm]
    have := portman (fun γ : Grp => (mu.restrict A).map (γ • ·)) (fun γ =>
      (Measure.map_mono Measure.restrict_le_self (hs γ)).trans (map_smul_mu γ).le) Cyl_gen Cyl_pi Cyl_univ (mu.real A) (l := cofinite)
      (fun B hB => by simp only [e _ (Cyl_m hB)]; exact mix_cyl hA hB) hB
    simpa only [e _ hB] using this
  have e : ∀ (γ : Grp) {A : Set Xs}, MeasurableSet A →
      (mu.restrict ((γ • ·) ⁻¹' B)).real A = mu.real (A ∩ (γ • ·) ⁻¹' B) := fun γ A hA => measureReal_restrict_apply hA
  have := portman (fun γ : Grp => mu.restrict ((γ • ·) ⁻¹' B)) (fun γ => Measure.restrict_le_self)
    Cyl_gen Cyl_pi Cyl_univ (mu.real B) (l := cofinite)
    (fun A hA => by simp only [e _ (Cyl_m hA)]; rw [mul_comm]; exact step A hA) hA
  simp only [e _ hA] at this
  rwa [mul_comm]

lemma mix_const {A B : Set Xs} (hA : MeasurableSet A) (hB : MeasurableSet B) {S : Set Grp} (hS : S.Infinite) {v : ℝ}
    (h : ∀ γ ∈ S, mu.real (A ∩ (γ • ·) ⁻¹' B) = v) : v = mu.real A * mu.real B := by
  have : (cofinite ⊓ 𝓟 S).NeBot := hS.cofinite_inf_principal_neBot
  refine tendsto_nhds_unique (l := cofinite ⊓ 𝓟 S) ?_ ((mixing hA hB).mono_left inf_le_left)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self S)] with γ hγ
  exact (h γ hγ).symm

lemma zero_one {E : Set Xs} (hE : MeasurableSet E) {S : Set Grp} (hS : S.Infinite)
    (h : ∀ γ ∈ S, ∀ᵐ x ∂mu, γ • x ∈ E ↔ x ∈ E) : (∀ᵐ x ∂mu, x ∈ E) ∨ ∀ᵐ x ∂mu, x ∉ E := by
  have h1 := mix_const hE hE hS (v := mu.real E) fun γ hγ => by
    refine measureReal_congr ?_
    filter_upwards [h γ hγ] with x hx
    exact ⟨fun h => h.1, fun h => ⟨h, hx.2 h⟩⟩
  have h2 : mu.real E = 0 ∨ mu.real E = 1 := by
    by_cases h0 : mu.real E = 0
    · exact Or.inl h0
    · right; have := mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm); exact this
  rcases h2 with h2 | h2
  · right
    rw [measureReal_eq_zero_iff] at h2
    exact measure_eq_zero_iff_ae_notMem.1 h2
  · left
    have h3 : mu.real Eᶜ = 0 := by rw [measureReal_compl hE, h2]; simp
    rw [measureReal_eq_zero_iff] at h3
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with x hx
    simpa using hx

/-- Free groups are torsion free. -/
lemma pow_inj {g : FF} (hg : g ≠ 1) : Function.Injective fun k : ℕ => g ^ k := by
  rw [injective_pow_iff_not_isOfFinOrder]
  intro h
  have hf : Finite (Subgroup.zpowers g) := finite_zpowers.2 h
  have e := IsFreeGroup.toFreeGroup (Subgroup.zpowers g)
  have hf' := Finite.of_equiv _ e.toEquiv
  have he : IsEmpty (IsFreeGroup.Generators (Subgroup.zpowers g)) := by
    by_contra hne
    rw [not_isEmpty_iff] at hne
    exact not_finite (FreeGroup (IsFreeGroup.Generators (Subgroup.zpowers g)))
  have : Subsingleton (Subgroup.zpowers g) := e.toEquiv.subsingleton
  exact hg (congrArg Subtype.val (Subsingleton.elim (⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g) 1))

instance : Infinite Grp := Infinite.of_injective (fun k : FF => Grp.mk k 0) fun _ _ h => congrArg Grp.g h

lemma ergodic {B : Set Xs} (hB : MeasurableSet B) (h : ∀ γ : Grp, ∀ᵐ x ∂mu, γ • x ∈ B ↔ x ∈ B) :
    (∀ᵐ x ∂mu, x ∈ B) ∨ ∀ᵐ x ∂mu, x ∉ B := zero_one hB infinite_univ fun γ _ => h γ

lemma half (b : Bool) : mu.real {x | cx 0 x 1 = b} = 1 / 2 := by
  have h := mu_cx (n := 0) (U := {x | x 1 = b}) (show MeasurableSet ((fun x : FF → Sn 0 => x 1) ⁻¹' {b}) from measurable_pi_apply _ .of_discrete)
  rw [measureReal_def (nu 0), nu_zero_bit] at h
  simpa using h

lemma nu_one (n) (s : Sn n) : nu n {x | x 1 = s} = (lev n).p {s} := by
  have h := isChain_chain (lev n).p (lev n).R (del_le n)
  have := h {1} (by constructor <;> simp [par, FreeGroup.one_eq_mk]) (fun _ => s)
  simp only [Finset.erase_singleton, Finset.prod_empty, mul_one] at this
  refine Eq.trans ?_ this
  unfold nu; congr 1; ext x; simp [cyl]

lemma pos_dir (n) {c : KK n} (hc : c ≠ 0) : ∃ s : Sn (n + 1), td n s = c ∧ (lev (n + 1)).p {s} ≠ 0 := by
  classical
  obtain ⟨s0, hs0⟩ : ∃ s0 : Sn n, (lev n).p {s0} ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : (lev n).p univ = 0 := by
      rw [← iUnion_of_singleton]; exact measure_iUnion_null h
    rw [measure_univ] at h1; exact one_ne_zero h1
  have hK := fun s => (lev n).K_prob (aa_le n) s
  refine ⟨St.init ⟨c, hc⟩ (fun _ => true) (fun _ => s0), rfl, ?_⟩
  have e : (lev (n + 1)).p {St.init ⟨c, hc⟩ (fun _ => true) (fun _ => s0)} =
      wInit n (lev n).p (St.init ⟨c, hc⟩ (fun _ => true) (fun _ => s0)) := piNext_apply (lev n).p ((lev n).K (aa n)) _
  refine e.trans_ne ?_
  unfold wInit
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
  · rw [unifDir, ProbabilityTheory.uniformOn_univ]
    refine ENNReal.div_ne_zero.2 ⟨?_, by simp⟩
    exact Measure.count_ne_zero ⟨⟨c, hc⟩, rfl⟩
  · split_ifs
    · exact mul_ne_zero (by simp) hs0
    · exact one_ne_zero

lemma free_mu {γ : Grp} (hγ : γ ≠ 1) : ∀ᵐ x ∂mu, γ • x ≠ x := by
  have hE : MeasurableSet {x : Xs | γ • x = x} := measurableSet_eq_fun (measurable_const_smul γ) measurable_id
  by_cases hg : γ.g = 1
  · have hh : γ.h ≠ 0 := fun h => hγ (Grp.ext' hg h)
    have hcen : ∀ δ : Grp, γ * δ = δ * γ := fun δ => Grp.ext' (by rw [Grp.g_mul, Grp.g_mul, hg, one_mul, mul_one])
      (by rw [Grp.h_mul, Grp.h_mul, add_comm])
    rcases zero_one hE infinite_univ (fun δ _ => Eventually.of_forall fun x => by
      simp only [mem_ofPred_eq]; rw [smul_smul, hcen, mul_smul]; exact smul_left_cancel_iff δ) with h | h
    · exfalso
      obtain ⟨K, hK⟩ := exists_bb γ.h
      obtain ⟨n, hn2, hn3⟩ : ∃ n, γ.h n ≠ 0 ∧ ∀ i, n + 1 ≤ i → γ.h i = 0 := by
        classical
        obtain ⟨i0, hne⟩ : ∃ i, γ.h i ≠ 0 := by
          by_contra h; push Not at h; exact hh (DFinsupp.ext h)
        have h1 := Nat.findGreatest_spec (P := fun m => γ.h m ≠ 0) (m := i0) (n := K)
          (by by_contra h; exact hne (hK i0 (by omega))) hne
        refine ⟨_, h1, fun i hi => ?_⟩
        by_contra h
        have hiK : i ≤ K := by by_contra h'; exact h (hK i (by omega))
        exact Nat.findGreatest_is_greatest hi hiK h
      obtain ⟨s, hs, hp⟩ := pos_dir n hn2
      have h0 : mu {x | cx (n + 1) x 1 = s} ≠ 0 := by
        have hm : MeasurableSet {x : FF → Sn (n + 1) | x 1 = s} :=
          show MeasurableSet ((fun x : FF → Sn (n + 1) => x 1) ⁻¹' {s}) from measurable_pi_apply _ .of_discrete
        have : mu {x | cx (n + 1) x 1 = s} = (lev (n + 1)).p {s} := by
          rw [← nu_one, ← map_cx, Measure.map_apply (meas_cx _) hm]; rfl
        rwa [this]
      refine h0 (measure_eq_zero_iff_ae_notMem.2 ?_)
      filter_upwards [h] with x hx hxs
      change γ • x = x at hx
      change cx (n + 1) x 1 = s at hxs
      have h1 := cx_low γ x hn3 1
      rw [hx, hg, inv_one, one_mul, hxs] at h1
      have h2 := bt_ac_dir s (h := γ.h) hs.symm
      rw [← h1] at h2
      cases hb : bt n s <;> simp [hb] at h2
    · exact h
  · have hS : (range fun k : ℕ => γ ^ k).Infinite := by
      refine infinite_range_of_injective fun a b hab => ?_
      have e : ∀ k : ℕ, (γ ^ k).g = γ.g ^ k := fun k => rfl
      have := congrArg Grp.g hab
      simp only [e] at this
      exact pow_inj hg this
    have hfix : ∀ k : ℕ, ∀ x : Xs, γ • x = x → γ ^ k • x = x := by
      intro k x hx
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_smul, hx, ih]
    set E := {x : Xs | γ • x = x}
    have hb : ∀ b, MeasurableSet {x : Xs | cx 0 x 1 = b} := fun b =>
      ((measurable_pi_apply (1 : FF)).comp (meas_cx 0)) (.of_discrete (s := {b}))
    have h1 := mix_const (hE.inter (hb true)) (hE.inter (hb false)) hS (v := 0) (by
      rintro _ ⟨k, rfl⟩
      have : (E ∩ {x | cx 0 x 1 = true}) ∩ (γ ^ k • ·) ⁻¹' (E ∩ {x | cx 0 x 1 = false}) = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨⟨a1, a2⟩, -, a4⟩
        rw [hfix k x a1, a2] at a4; exact Bool.noConfusion a4
      rw [this]; simp)
    rcases zero_one hE hS (by
      rintro _ ⟨k, rfl⟩
      refine Eventually.of_forall fun x => ?_
      change γ • γ ^ k • x = γ ^ k • x ↔ γ • x = x
      rw [smul_smul, ← pow_succ', pow_succ, mul_smul]; exact smul_left_cancel_iff _) with h | h
    · exfalso
      have e : ∀ b, mu.real (E ∩ {x | cx 0 x 1 = b}) = 1 / 2 := fun b => by
        rw [← half b]; refine measureReal_congr ?_
        filter_upwards [h] with x hx
        exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      rw [e true, e false] at h1; norm_num at h1
    · exact h

instance : NullSingletonClass mu := ⟨fun x => by
  by_contra hne
  have h1 : ∀ γ : Grp, γ ≠ 1 → γ • x ≠ x := by
    intro γ hγ heq
    exact hne (measure_mono_null (singleton_subset_iff.2 (by simpa using heq)) (ae_iff.1 (free_mu hγ)))
  have h2 := mix_const (measurableSet_singleton x) (measurableSet_singleton x)
    (S := {1}ᶜ) (finite_singleton (1 : Grp)).infinite_compl (v := 0) (fun γ hγ => by
      have : ({x} : Set Xs) ∩ (γ • ·) ⁻¹' {x} = ∅ := by
        ext y; simp only [mem_inter_iff, mem_singleton_iff, mem_preimage, mem_empty_iff_false, iff_false]
        rintro ⟨rfl, h⟩; exact h1 γ hγ h
      rw [this]; simp)
  have h3 : mu.real {x} = 0 := by simpa using h2
  exact hne ((measureReal_eq_zero_iff).1 h3)⟩

end PopaMixing
