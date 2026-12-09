import Mathlib

/-!
# Day 15: Intersection
-/

example (x : U) (A B : Set U) (h : x ∈ A ∧ x ∈ B) : x ∈ A := by
  exact h.left


/-! Key facts used below:
* `A ⊆ B` unfolds to `∀ x, x ∈ A → x ∈ B`, so `h1 ha` works and `fun` can prove it.
* `x ∈ A ∩ B` is definitionally `x ∈ A ∧ x ∈ B`, so `⟨_, _⟩`, `.1`/`.2`, and
  pattern matching work on it directly (no `rewrite [Set.mem_inter_iff]` needed). -/

/-- If `A` is a subset of both `B` and `C`, then `A ⊆ B ∩ C`. -/
example (A B C : Set U) (h1 : A ⊆ B) (h2 : A ⊆ C) : A ⊆ B ∩ C  := by
  intro a ainA
  have ainB := h1 ainA
  have ainC := h2 ainA
  exact ⟨ainB, ainC⟩

-- Alternative 1: same idea, without intermediate `have`s.
example (A B C : Set U) (h1 : A ⊆ B) (h2 : A ⊆ C) : A ⊆ B ∩ C := by
  intro a ha
  exact ⟨h1 ha, h2 ha⟩

-- Alternative 2: term mode. "Given any a ∈ A, build the pair (a ∈ B, a ∈ C)."
example (A B C : Set U) (h1 : A ⊆ B) (h2 : A ⊆ C) : A ⊆ B ∩ C :=
  fun _ ha => ⟨h1 ha, h2 ha⟩

-- Alternative 3: Mathlib lemma `Set.subset_inter : A ⊆ B → A ⊆ C → A ⊆ B ∩ C`.
example (A B C : Set U) (h1 : A ⊆ B) (h2 : A ⊆ C) : A ⊆ B ∩ C :=
  Set.subset_inter h1 h2

/-- Intersection is commutative (one direction). -/
example (A B : Set U) : A ∩ B ⊆ B ∩ A  := by
  intro a ainAB
  rewrite [Set.mem_inter_iff] at ainAB
  rewrite [Set.mem_inter_iff]
  exact ⟨ainAB.right, ainAB.left⟩

-- Alternative 1: destructure `a ∈ A ∩ B` into its two parts directly in `intro`.
example (A B : Set U) : A ∩ B ⊆ B ∩ A := by
  intro a ⟨ha, hb⟩
  exact ⟨hb, ha⟩

-- Alternative 2: term mode. Swap the two components of the `∧`.
example (A B : Set U) : A ∩ B ⊆ B ∩ A :=
  fun _ h => ⟨h.2, h.1⟩

-- Alternative 3: rewrite with `Set.inter_comm : A ∩ B = B ∩ A`.
-- The goal becomes `B ∩ A ⊆ B ∩ A`, which `rw` closes automatically by `rfl`.
example (A B : Set U) : A ∩ B ⊆ B ∩ A := by
  rw [Set.inter_comm]


/-- Intersection is associative. -/
example (A B C : Set U) : (A ∩ B) ∩ C = A ∩ (B ∩ C)  := by
  ext x                                   -- goal: x ∈ (A ∩ B) ∩ C ↔ x ∈ A ∩ (B ∩ C)
  apply Iff.intro
  -- (→) x ∈ (A ∩ B) ∩ C  means  (x ∈ A ∧ x ∈ B) ∧ x ∈ C; regroup the parts.
  · intro ⟨⟨xinA, xinB⟩, xinC⟩
    exact ⟨xinA, ⟨xinB, xinC⟩⟩
  -- (←) x ∈ A ∩ (B ∩ C)  means  x ∈ A ∧ (x ∈ B ∧ x ∈ C); regroup the other way.
  · intro ⟨xinA, ⟨xinB, xinC⟩⟩
    exact ⟨⟨xinA, xinB⟩, xinC⟩

-- Alternative 1: `constructor` instead of `apply Iff.intro`.
-- `↔` is a structure with one constructor (`Iff.intro`), so `constructor` splits
-- the goal into the same two subgoals: `mp` (→) and `mpr` (←).
-- (`constructor` also splits `∧` goals into their two parts.)
example (A B C : Set U) : (A ∩ B) ∩ C = A ∩ (B ∩ C)  := by
  ext x
  constructor
  -- (→) unpack (x ∈ A ∧ x ∈ B) ∧ x ∈ C, repack as x ∈ A ∧ (x ∈ B ∧ x ∈ C).
  · intro ⟨⟨xinA, xinB⟩, xinC⟩
    exact ⟨xinA, ⟨xinB, xinC⟩⟩
  -- (←) unpack x ∈ A ∧ (x ∈ B ∧ x ∈ C), repack as (x ∈ A ∧ x ∈ B) ∧ x ∈ C.
  · intro ⟨xinA, ⟨xinB, xinC⟩⟩
    exact ⟨⟨xinA, xinB⟩, xinC⟩

-- Alternative 2: no `ext`; prove the equality as two inclusions.
-- `Set.Subset.antisymm : A ⊆ B → B ⊆ A → A = B` ("each set is a subset of the other").
-- Without `ext`, the goal is `=`, not `↔`, so `Iff.intro`/`constructor` would fail here.
example (A B C : Set U) : (A ∩ B) ∩ C = A ∩ (B ∩ C) := by
  apply Set.Subset.antisymm   -- goals: (A ∩ B) ∩ C ⊆ A ∩ (B ∩ C), and the reverse
  -- Each `⊆` goal is `∀ x, x ∈ _ → x ∈ _`, so we introduce `x` in each branch.
  -- (⊆) unpack (x ∈ A ∧ x ∈ B) ∧ x ∈ C, repack as x ∈ A ∧ (x ∈ B ∧ x ∈ C).
  · intro x ⟨⟨xinA, xinB⟩, xinC⟩
    exact ⟨xinA, ⟨xinB, xinC⟩⟩
  -- (⊇) unpack x ∈ A ∧ (x ∈ B ∧ x ∈ C), repack as (x ∈ A ∧ x ∈ B) ∧ x ∈ C.
  · intro x ⟨xinA, ⟨xinB, xinC⟩⟩
    exact ⟨⟨xinA, xinB⟩, xinC⟩

-- Alternative 3: Mathlib lemma `Set.inter_assoc`.
example (A B C : Set U) : (A ∩ B) ∩ C = A ∩ (B ∩ C) :=
  Set.inter_assoc A B C
