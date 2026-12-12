import Mathlib

/-!
# Day 16: Or
-/

example (x : U) (A B : Set U) (h : x ∈ A) : x ∈ A ∨ x ∈ B := by
  exact Or.inl h

example (A B : Set U) : B ⊆ A ∪ B  := by
  intro x h
  rw [Set.mem_union]
  exact Or.inr h

example (A B C : Set U) (h1 : A ⊆ C) (h2 : B ⊆ C) : A ∪ B ⊆ C  := by
  intro x h3
  rcases h3 with ha | hb
  · exact h1 ha
  · exact h2 hb

-- same proof using `cases ... with`: branches are named by Or's constructors
example (A B C : Set U) (h1 : A ⊆ C) (h2 : B ⊆ C) : A ∪ B ⊆ C  := by
  intro x h3
  cases h3 with
  | inl ha => exact h1 ha
  | inr hb => exact h2 hb

-- same proof using `obtain`: positional pattern, like rcases
example (A B C : Set U) (h1 : A ⊆ C) (h2 : B ⊆ C) : A ∪ B ⊆ C  := by
  intro x h3
  obtain ha | hb := h3
  · exact h1 ha
  · exact h2 hb

theorem union_subset_swap (A B : Set U) : A ∪ B ⊆ B ∪ A  := by
  intro x h
  rcases h with ha | hb
  · exact Or.inr ha
  · exact Or.inl hb

example (A B : Set U) : A ∪ B = B ∪ A  := by
  apply Set.Subset.antisymm
  · exact union_subset_swap A B
  · exact union_subset_swap B A

theorem union_assoc (A B C : Set U) : (A ∪ B) ∪ C = A ∪ (B ∪ C)  := by
  apply Set.Subset.antisymm
  -- (A ∪ B) ∪ C ⊆ A ∪ (B ∪ C)
  · intro x h
    rcases h with (ha | hb) | hc
    · exact Or.inl ha             -- x ∈ A
    · exact Or.inr (Or.inl hb)    -- x ∈ B
    · exact Or.inr (Or.inr hc)    -- x ∈ C
  -- A ∪ (B ∪ C) ⊆ (A ∪ B) ∪ C
  · intro x h
    rcases h with ha | (hb | hc)
    · exact Or.inl (Or.inl ha)    -- x ∈ A
    · exact Or.inl (Or.inr hb)    -- x ∈ B
    · exact Or.inr hc             -- x ∈ C

example (A B C : Set U) (h1 : A ∪ C ⊆ B ∪ C) (h2 : A ∩ C ⊆ B ∩ C) : A ⊆ B  := by
  intro x xa
  have xaorc : x ∈ A ∪ C := Or.inl xa
  have xborc := h1 xaorc
  rcases xborc with xb | xc
  · exact xb
  · have xac : x ∈ A ∩ C := ⟨xa, xc⟩
    exact (h2 xac).left
