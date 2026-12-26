module

public import Mathlib

@[expose] public section

/-! The pairing of an elementary abelian 2-group along a random direction, and the state space. -/
open MeasureTheory
open scoped ENNReal
namespace PopaMixing

abbrev KK (n : ℕ) := Fin (n + 1) → ZMod 2

variable {n : ℕ}

lemma kk_add_self (k : KK n) : k + k = 0 := by ext i; exact CharTwo.add_self_eq_zero _
lemma kk_add_cancel (j k : KK n) : j + k + k = j := by rw [add_assoc, kk_add_self, add_zero]
lemma zmod2_ne {x : ZMod 2} (h : x ≠ 0) : x = 1 := by revert x; decide

open Classical in
noncomputable def piv (t : KK n) : Fin (n + 1) := if h : ∃ i, t i = 1 then h.choose else 0

lemma piv_spec {t : KK n} (h : t ≠ 0) : t (piv t) = 1 := by
  have h' : ∃ i, t i = 1 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact ⟨i, zmod2_ne hi⟩
  rw [piv, dif_pos h']; exact h'.choose_spec

noncomputable def rep (t j : KK n) : KK n := if j (piv t) = 0 then j else j + t

lemma rep_zero (t : KK n) : rep t 0 = 0 := by simp [rep]

lemma rep_cases (t j : KK n) : rep t j = j ∨ rep t j = j + t := by
  unfold rep; split_ifs <;> simp

lemma rep_add {t : KK n} (h : t ≠ 0) (j : KK n) : rep t (j + t) = rep t j := by
  have := piv_spec h
  by_cases hj : j (piv t) = 0
  · have : (j + t) (piv t) ≠ 0 := by simp [hj, this]
    simp only [rep, hj, this, if_true, if_false]; exact kk_add_cancel j t
  · have h2 : (j + t) (piv t) = 0 := by
      rw [Pi.add_apply, zmod2_ne hj, this]; decide
    simp only [rep, hj, h2, if_true, if_false]

lemma rep_rep {t : KK n} (h : t ≠ 0) (j : KK n) : rep t (rep t j) = rep t j := by
  rcases rep_cases t j with h1 | h1
  · rw [h1, h1]
  · conv_lhs => rw [h1]
    exact rep_add h j

lemma rep_shift {t : KK n} (h : t ≠ 0) (j c : KK n) : rep t (rep t (j + c) + c) = rep t j := by
  rcases rep_cases t (j + c) with h1 | h1 <;> rw [h1]
  · rw [kk_add_cancel]
  · rw [add_right_comm, kk_add_cancel, rep_add h]

lemma rep_ne_zero {t j : KK n} (h0 : j ≠ 0) (h1 : j ≠ t) : rep t j ≠ 0 := by
  rcases rep_cases t j with h | h <;> rw [h]
  · exact h0
  · intro h2; apply h1
    have := congrArg (· + t) h2
    simpa [kk_add_cancel] using this

lemma rep_swap {t : KK n} (h : t ≠ 0) (j : KK n) : rep t (j + t) = j + t ↔ rep t j ≠ j := by
  rw [rep_add h]
  rcases rep_cases t j with h1 | h1 <;> rw [h1] <;> simp [h]

lemma prod_rep_shift {t : KK n} (h : t ≠ 0) (c : KK n) (G : KK n → ℝ≥0∞) (hG : ∀ j, G (j + t) = G j) :
    (∏ j, if rep t j = j then G (j + c) else 1) = ∏ j, if rep t j = j then G j else 1 := by
  have hG' : ∀ j, G (rep t j) = G j := fun j => by
    rcases rep_cases t j with h1 | h1 <;> rw [h1]; exact hG j
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  refine Finset.prod_nbij' (fun j => rep t (j + c)) (fun j => rep t (j + c)) ?_ ?_ ?_ ?_ ?_
  · intro j _; simp [rep_rep h]
  · intro j _; simp [rep_rep h]
  · intro j hj; simp only [Finset.mem_filter] at hj; rw [rep_shift h, hj.2]
  · intro j hj; simp only [Finset.mem_filter] at hj; rw [rep_shift h, hj.2]
  · intro j _; rw [hG']

/-- One step of the recursive construction of states: a nonzero direction, signs which are odd
along the direction, and old states which are even along it. -/
@[ext] structure St (n : ℕ) (S : Type) where
  t : KK n
  ht : t ≠ 0
  b : KK n → Bool
  hb : ∀ j, b (j + t) = !b j
  z : KK n → S
  hz : ∀ j, z (j + t) = z j

variable {S : Type}

instance [Finite S] : Finite (St n S) :=
  Finite.of_injective (fun s : St n S => (s.t, s.b, s.z)) fun s s' h => by
    simp only [Prod.mk.injEq] at h
    exact St.ext h.1 h.2.1 h.2.2

instance : MeasurableSpace (St n S) := ⊤
instance : DiscreteMeasurableSpace (St n S) := ⟨fun _ => trivial⟩

lemma St.z_rep (s : St n S) (j) : s.z (rep s.t j) = s.z j := by
  rcases rep_cases s.t j with h | h <;> rw [h]; exact s.hz j

abbrev Dir (n : ℕ) := {t : KK n // t ≠ 0}

instance : Nonempty (Dir n) := ⟨⟨fun _ => 1, fun h => by simpa using congrFun h 0⟩⟩

/-- A fresh state. -/
noncomputable def St.init (t : Dir n) (b0 : KK n → Bool) (z0 : KK n → S) : St n S where
  t := t.1
  ht := t.2
  b j := if rep t.1 j = j then b0 j else !b0 (rep t.1 j)
  hb j := by
    have h1 := rep_swap t.2 j
    by_cases h : rep t.1 j = j
    · rw [if_neg (by rw [h1]; simpa using h), if_pos h, rep_add t.2, h]
    · rw [if_pos (h1.2 h), if_neg h, Bool.not_not]
      rcases rep_cases t.1 j with h2 | h2
      · exact absurd h2 h
      · rw [h2]
  z j := z0 (rep t.1 j)
  hz j := by rw [rep_add t.2]

/-- Move all old states along the maps `e`. -/
noncomputable def St.move (e : KK n → S → S) (s : St n S) : St n S :=
  { s with
    z := fun j => e (rep s.t j) (s.z j)
    hz := fun j => by rw [rep_add s.ht, s.hz] }

lemma St.init_eq_iff (t : Dir n) (b0 z0) (s : St n S) :
    St.init t b0 z0 = s ↔ t.1 = s.t ∧ ∀ j, rep s.t j = j → b0 j = s.b j ∧ z0 j = s.z j := by
  constructor
  · rintro rfl; exact ⟨rfl, fun j hj => by simp only [St.init] at *; simp [hj]⟩
  · rintro ⟨h1, h2⟩
    have hr : ∀ j, rep s.t (rep s.t j) = rep s.t j := rep_rep s.ht
    refine St.ext h1 ?_ ?_
    · ext1 j
      simp only [St.init, h1]
      split_ifs with h
      · exact (h2 j h).1
      · rw [(h2 _ (hr j)).1]
        rcases rep_cases s.t j with h3 | h3
        · exact absurd h3 h
        · rw [h3, s.hb, Bool.not_not]
    · ext1 j
      simp only [St.init, h1]
      rw [(h2 _ (hr j)).2, s.z_rep]

lemma St.move_eq_iff (e) (s s' : St n S) :
    St.move e s = s' ↔ (s.t = s'.t ∧ s.b = s'.b) ∧ ∀ j, rep s.t j = j → e j (s.z j) = s'.z j := by
  constructor
  · rintro rfl; exact ⟨⟨rfl, rfl⟩, fun j hj => by simp [St.move, hj]⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine St.ext h1 h2 ?_
    ext1 j
    have := h3 _ (rep_rep s.ht j)
    simp only [St.move]
    rw [s.z_rep] at this; rw [this, h1, s'.z_rep]

/-- The action on states. -/
def St.act (c : KK n) (σ : S → S) (s : St n S) : St n S where
  t := s.t
  ht := s.ht
  b j := s.b (j + c)
  hb j := by rw [add_right_comm, s.hb]
  z j := σ (s.z (j + c))
  hz j := by rw [add_right_comm, s.hz]

end PopaMixing
