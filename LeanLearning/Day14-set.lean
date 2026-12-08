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


example (A : Set U) : Aᶜᶜ = A := by
  ext x
  rw [Set.mem_compl_iff, Set.mem_compl_iff]
  push Not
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
