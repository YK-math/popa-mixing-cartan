module

public import Mathlib
public import PopaMixing.Defs

@[expose] public section

/-! The group is not amenable. -/
namespace PopaMixing
open Set

/-- The elements whose free coordinate starts with the letter `p`. -/
def hd (p : Fin 2 × Bool) : Set Grp := {γ | (FreeGroup.toWord γ.1).head? = some p}

/-- The free generators. -/
def gen (a : Fin 2) : Grp := (FreeGroup.of a, 1)

lemma hd_cover (a : Fin 2) (γ : Grp) : γ ∈ hd (a, true) ∨
    γ ∈ (gen a * ·) '' hd (a, false) := by
  by_cases h : γ ∈ hd (a, true)
  · exact Or.inl h
  · right
    refine ⟨(gen a)⁻¹ * γ, ?_, mul_inv_cancel_left _ _⟩
    change (FreeGroup.toWord ((FreeGroup.of a)⁻¹ * γ.1)).head? = some (a, false)
    have e : (FreeGroup.of a)⁻¹ = FreeGroup.mk [(a, false)] := by simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
    rw [e, FreeGroup.toWord_mk_mul_eq]
    have h' : ¬ (FreeGroup.toWord γ.1).head? = some (a, !false) := h
    exact (congrArg List.head? (if_neg h')).trans rfl

theorem not_amenable : ¬ IsAmenable Grp := by
  rintro ⟨m, h0, h1, hadd, hinv⟩
  have mono : ∀ A B : Set Grp, A ⊆ B → m A ≤ m B := fun A B h => by
    have := hadd A (B \ A) disjoint_sdiff_right
    rw [union_sdiff_cancel h] at this; linarith [h0 (B \ A)]
  have sub : ∀ A B : Set Grp, m (A ∪ B) ≤ m A + m B := fun A B => by
    have := hadd A (B \ A) disjoint_sdiff_right
    rw [union_sdiff_self] at this; linarith [mono (B \ A) B sdiff_subset]
  have key : ∀ a : Fin 2, 1 ≤ m (hd (a, true)) + m (hd (a, false)) := fun a => by
    have h2 := sub (hd (a, true)) ((gen a * ·) '' hd (a, false))
    have h3 : hd (a, true) ∪ (gen a * ·) '' hd (a, false) = univ := eq_univ_of_forall (hd_cover a)
    rw [hinv, h3, h1] at h2; exact h2
  have dis : ∀ p q : Fin 2 × Bool, p ≠ q → Disjoint (hd p) (hd q) := fun p q hpq =>
    disjoint_left.2 fun γ hp hq => hpq (Option.some.inj (hp.symm.trans hq))
  have e1 := hadd _ _ (dis (0, true) (0, false) (by simp))
  have e2 := hadd _ _ (dis (1, true) (1, false) (by simp))
  have e3 := hadd (hd (0, true) ∪ hd (0, false)) (hd (1, true) ∪ hd (1, false)) (by
    simp only [disjoint_union_left, disjoint_union_right]
    exact ⟨⟨dis _ _ (by simp), dis _ _ (by simp)⟩, dis _ _ (by simp), dis _ _ (by simp)⟩)
  have := mono _ _ (subset_univ ((hd (0, true) ∪ hd (0, false)) ∪ (hd (1, true) ∪ hd (1, false))))
  linarith [key 0, key 1]

end PopaMixing
