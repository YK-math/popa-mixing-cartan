module

public import Mathlib

@[expose] public section

/-! Geometry of the Cayley tree of the free group: parents, ancestors, balls. -/
namespace PopaMixing

abbrev FF := FreeGroup (Fin 2)

/-- Remove the last letter of the reduced word. -/
def par (v : FF) : FF := FreeGroup.mk v.toWord.dropLast

/-- One-letter elements. -/
def letter (p : Fin 2 × Bool) : FF := FreeGroup.mk [p]

lemma toWord_par (v : FF) : (par v).toWord = v.toWord.dropLast := by
  rw [par, FreeGroup.toWord_mk]
  exact (FreeGroup.isReduced_toWord.infix (List.dropLast_prefix _).isInfix).reduce_eq

lemma norm_par (v : FF) : (par v).norm = v.norm - 1 := by
  simp [FreeGroup.norm, toWord_par]

lemma norm_pos {v : FF} (h : v ≠ 1) : 0 < v.norm := by
  rcases Nat.eq_zero_or_pos v.norm with h0 | h0
  · exact absurd (FreeGroup.norm_eq_zero.1 h0) h
  · exact h0

lemma norm_par_lt {v : FF} (h : v ≠ 1) : (par v).norm < v.norm := by
  have := norm_pos h; rw [norm_par]; omega

@[simp] lemma par_one : par 1 = 1 := by simp [par, FreeGroup.one_eq_mk]

lemma letter_toWord (p) : (letter p).toWord = [p] := by
  simp [letter, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]

lemma letter_ne_one (p) : letter p ≠ 1 := by
  intro h
  have := letter_toWord p
  rw [h] at this; simp at this

lemma par_letter (p) : par (letter p) = 1 := by
  apply FreeGroup.toWord_injective; simp [toWord_par, letter_toWord]

lemma letter_inv (p : Fin 2 × Bool) : (letter p)⁻¹ = letter (p.1, !p.2) := by
  simp [letter, FreeGroup.inv_mk, FreeGroup.invRev]

/-- Right multiplication by a letter moves to a child or to the parent. -/
lemma step_cases (v : FF) (p) :
    (par (v * letter p) = v ∧ v * letter p ≠ 1) ∨ (par v = v * letter p ∧ v ≠ 1) := by
  obtain ⟨a, b⟩ := p
  have h := FreeGroup.toWord_mul_mk_eq a b v
  by_cases hc : v.toWord.getLast? = some (a, !b)
  · right
    rw [if_pos hc] at h
    refine ⟨FreeGroup.toWord_injective ?_, ?_⟩
    · rw [toWord_par, letter, h]
    · rintro rfl; simp at hc
  · left
    rw [if_neg hc] at h
    refine ⟨FreeGroup.toWord_injective ?_, ?_⟩
    · rw [toWord_par, letter, h]; simp
    · intro h1; rw [letter] at h1; rw [h1] at h; simp at h

/-- Left multiplication by a letter commutes with the parent map away from two vertices. -/
lemma par_letter_mul (p) (u : FF) (h1 : u ≠ 1) (h2 : letter p * u ≠ 1) :
    par (letter p * u) = letter p * par u := by
  obtain ⟨a, b⟩ := p
  have h := FreeGroup.toWord_mk_mul_eq a b u
  have h' := FreeGroup.toWord_mk_mul_eq a b (par u)
  apply FreeGroup.toWord_injective
  rw [toWord_par]
  simp only [letter] at *
  rw [h, h', toWord_par]
  have hu : u.toWord ≠ [] := by simpa using h1
  have hu2 : (FreeGroup.mk [(a, b)] * u).toWord ≠ [] := by
    rw [Ne, FreeGroup.toWord_eq_nil_iff]; exact h2
  rw [h] at hu2
  generalize u.toWord = L at *
  match L with
  | [] => simp at hu
  | [x] =>
    by_cases hx : x = (a, !b)
    · simp [hx] at hu2
    · simp [hx]
  | x :: y :: L =>
    by_cases hx : x = (a, !b)
    · simp [hx]
    · simp [hx]

/-- Prefix-closed finite sets of vertices. -/
def ParClosed (T : Finset FF) : Prop := (1 : FF) ∈ T ∧ ∀ v ∈ T, par v ∈ T

lemma finite_norm_le (r : ℕ) : {v : FF | v.norm ≤ r}.Finite := by
  have : {v : FF | v.norm ≤ r} ⊆ FreeGroup.mk '' {l | l.length ≤ r} := by
    intro v hv
    exact ⟨v.toWord, hv, FreeGroup.mk_toWord⟩
  exact ((List.finite_length_le _ r).image _).subset this

noncomputable def ball (r : ℕ) : Finset FF := (finite_norm_le r).toFinset

@[simp] lemma mem_ball {r : ℕ} {v : FF} : v ∈ ball r ↔ v.norm ≤ r := by simp [ball]

lemma parClosed_ball (r : ℕ) : ParClosed (ball r) := by
  refine ⟨by simp, fun v hv => ?_⟩
  rw [mem_ball] at *; rw [norm_par]; omega

lemma exists_ball (C : Finset FF) : ∃ r, C ⊆ ball r :=
  ⟨C.sup FreeGroup.norm, fun v hv => mem_ball.2 (Finset.le_sup (f := FreeGroup.norm) hv)⟩

/-- `w` is an ancestor of `v`. -/
def Anc (w v : FF) : Prop := ∃ k, par^[k] v = w

lemma Anc.refl (v : FF) : Anc v v := ⟨0, rfl⟩

lemma Anc.child {w v : FF} (h : Anc w (par v)) : Anc w v := by
  obtain ⟨k, hk⟩ := h; exact ⟨k + 1, by simpa using hk⟩

lemma Anc.norm_le {w v : FF} (h : Anc w v) : w.norm ≤ v.norm := by
  obtain ⟨k, rfl⟩ := h
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih.trans (by rw [norm_par]; omega)

lemma norm_iter (v : FF) (i : ℕ) : (par^[i] v).norm = v.norm - i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', norm_par, ih]; omega

@[elab_as_elim]
lemma right_induction {P : FF → Prop} (h1 : P 1)
    (h : ∀ v p, (v * letter p).norm = v.norm + 1 → P v → P (v * letter p)) (v : FF) : P v := by
  induction hn : v.norm generalizing v with
  | zero => rw [FreeGroup.norm_eq_zero.1 hn]; exact h1
  | succ n ih =>
    have hne : v.toWord ≠ [] := by
      intro h0; simp [FreeGroup.norm, h0] at hn
    have hv : v = par v * letter (v.toWord.getLast hne) := by
      conv_lhs => rw [← FreeGroup.mk_toWord (x := v), ← List.dropLast_append_getLast hne]
      simp [par, letter, FreeGroup.mul_mk]
    have hp : (par v).norm = n := by rw [norm_par]; omega
    rw [hv]
    exact h _ _ (by rw [← hv, hp, hn]) (ih _ hp)

/-- High ancestors of `g` are ancestors of all points near `g`. -/
lemma anc_near (g b : FF) (i : ℕ) (hi : b.norm ≤ i) : Anc (par^[i] g) (g * b) := by
  induction b using right_induction generalizing i with
  | h1 => exact ⟨i, by simp⟩
  | h b p hn ih =>
    rw [hn] at hi
    rw [← mul_assoc]
    rcases step_cases (g * b) p with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact Anc.child (by rw [h1]; exact ih i (by omega))
    · rw [← h1]
      obtain ⟨k, hk⟩ := ih i (by omega)
      cases k with
      | succ k => exact ⟨k, by simpa using hk⟩
      | zero =>
        exfalso
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        obtain ⟨l, hl⟩ := ih j (by omega)
        have h3 : par^[l] (par (g * b)) = g * b := by
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hl,
            ← Function.iterate_succ_apply' par j g, ← hk]; simp
        have := (show Anc (g * b) (par (g * b)) from ⟨l, h3⟩).norm_le
        have := norm_par_lt h2
        omega

end PopaMixing
