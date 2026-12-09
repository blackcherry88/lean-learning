import Mathlib

/-!
# Day 14: Sets

Subset proofs: `A ⊆ B` means every element of `A` is in `B`.
-/

example (x : U) (A B C : Set U)
    (h1 : A ⊆ B) (h2 : B ⊆ C) (h3 : x ∈ A) : x ∈ C  := by
  exact h2 (h1 h3)

example (x : U) (A B C : Set U)
    (h1 : A ⊆ B) (h2 : B ⊆ C) (h3 : x ∈ A) : x ∈ C  := by
  exact h1.trans h2 h3

example {x : U} {A B C : Set U} (h1 : A ⊆ B) (h2 : x ∈ B → x ∈ C) : x ∈ A → x ∈ C := by
  intro xa
  have xc := h2 (h1 xa)
  assumption


example {A B : Set U} {x : U} (h1 : x ∈ A) (h2 : x ∉ B) : ¬A ⊆ B := by
  by_contra asubb
  have xb := asubb h1
  exact h2 xb


/-- Double complement: `Aᶜᶜ = A`.
Note: `a ∉ s` is just notation for `¬(a ∈ s)`. -/
example (A : Set U) : Aᶜᶜ = A := by
  ext x                                       -- goal: x ∈ Aᶜᶜ ↔ x ∈ A
  -- `Set.mem_compl_iff : a ∈ sᶜ ↔ a ∉ s`. `Aᶜᶜ` is `(Aᶜ)ᶜ`, so we need it twice:
  -- 1st rewrite (s := Aᶜ) peels the outer complement: x ∉ Aᶜ ↔ x ∈ A
  -- 2nd rewrite (s := A) peels the inner one, which only appears after the 1st:
  --   ¬¬(x ∈ A) ↔ x ∈ A
  -- (`rw` fixes `s` from its first match, so one call can't do both.)
  rw [Set.mem_compl_iff, Set.mem_compl_iff]
  push Not                                    -- remove double negation: x ∈ A ↔ x ∈ A
  rfl

/-- Contrapositive for subsets: `A ⊆ B` exactly when `Bᶜ ⊆ Aᶜ`. -/
example (A B : Set U) : A ⊆ B ↔ Bᶜ ⊆ Aᶜ := by
  apply Iff.intro
  -- (→) Given `A ⊆ B`, taking complements reverses the inclusion.
  · intro h
    have h2 := Set.compl_subset_compl_of_subset h   -- h2 : Bᶜ ⊆ Aᶜ
    exact h2
  -- (←) Given `Bᶜ ⊆ Aᶜ`, take complements again, then cancel the double complements.
  · intro h
    have h2 := Set.compl_subset_compl_of_subset h   -- h2 : Aᶜᶜ ⊆ Bᶜᶜ
    rewrite [compl_compl, compl_compl] at h2    -- h2 : A ⊆ B
    exact h2
