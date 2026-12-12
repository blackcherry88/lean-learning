import Mathlib

/-!
# Day 17: Family Intersetion
-/

example (A : Set U) (F : Set (Set U)) (h1 : A ∈ F) : ⋂₀ F ⊆ A  := by
  intro x h
  rw [Set.mem_sInter] at h
  have xa := h A h1
  exact xa

-- A bigger family has a smaller intersection: if F ⊆ G, then ⋂₀ G ⊆ ⋂₀ F.
example (F G : Set (Set U)) (hFG : F ⊆ G) : ⋂₀ G ⊆ ⋂₀ F := by
  -- Take any x in ⋂₀ G.
  intro x hxG
  -- hxG : ∀ t ∈ G, x ∈ t   (x is in every set of G)
  rw [Set.mem_sInter] at hxG
  -- Goal : ∀ t ∈ F, x ∈ t  (show x is in every set of F)
  rw [Set.mem_sInter]
  -- Take any set t in F.
  intro t htF
  -- Since F ⊆ G, t is also in G.
  have htG : t ∈ G := hFG htF
  -- x is in every set of G, so x is in t.
  exact hxG t htG

/-! ### Simpler versions of the same proof -/

-- 1. Skip `rw`: `x ∈ ⋂₀ G` already means `∀ t ∈ G, x ∈ t` by definition.
example (F G : Set (Set U)) (hFG : F ⊆ G) : ⋂₀ G ⊆ ⋂₀ F := by
  intro x hxG t htF
  exact hxG t (hFG htF)

-- 2. Work backwards with `apply`.
example (F G : Set (Set U)) (hFG : F ⊆ G) : ⋂₀ G ⊆ ⋂₀ F := by
  intro x hxG t htF
  -- Goal: x ∈ t.
  -- hxG : ∀ s, s ∈ G → x ∈ s. Its conclusion `x ∈ s` matches the goal when s := t,
  -- so `apply hxG` leaves its premise to prove instead.
  -- "To show x ∈ t, it's enough to show t ∈ G (x is in every set of G)."
  apply hxG      -- goal: t ∈ G
  -- hFG : F ⊆ G, i.e. ∀ s, s ∈ F → s ∈ G. Same idea: the goal becomes t ∈ F.
  apply hFG      -- goal: t ∈ F
  exact htF

-- 3. Term mode: the proof is just a function.
example (F G : Set (Set U)) (hFG : F ⊆ G) : ⋂₀ G ⊆ ⋂₀ F :=
  fun _ hxG t htF => hxG t (hFG htF)

-- 4. Use the Mathlib lemma.
example (F G : Set (Set U)) (hFG : F ⊆ G) : ⋂₀ G ⊆ ⋂₀ F :=
  Set.sInter_subset_sInter hFG


-- The intersection of two sets is the intersection of the family {A, B}.
example (A B : Set U) : A ∩ B = ⋂₀ {A, B} := by
  ext x
  -- Goal: x ∈ A ∩ B ↔ ∀ t ∈ {A, B}, x ∈ t
  rw [Set.mem_sInter]
  constructor
  · -- (→) x is in both A and B, so it is in every member of {A, B}.
    intro hxAB t htAB
    -- t ∈ {A, B} means t = A ∨ t = B.
    rcases htAB with htA | htB
    · rw [htA]
      exact hxAB.left
    · rw [htB]
      exact hxAB.right
  · -- (←) x is in every member of {A, B}; A and B are members.
    intro hx
    -- The type annotation tells Lean {A, B} is a `Set (Set U)`,
    -- so `A ∈ {A, B}` unfolds to `A = A ∨ A = B`.
    have hA : A ∈ ({A, B} : Set (Set U)) := Or.inl rfl
    have hB : B ∈ ({A, B} : Set (Set U)) := Or.inr rfl
    exact ⟨hx A hA, hx B hB⟩

-- Same proof, using Mathlib membership lemmas instead of `Or.inl rfl` / `Or.inr rfl`.
-- (Mathlib has no `Set.mem_pair`; `{A, B}` is notation for `insert A {B}`.)
--   Set.mem_insert A {B}                      : A ∈ insert A {B}
--   Set.mem_insert_of_mem A (mem_singleton B) : B ∈ insert A {B}
example (A B : Set U) : A ∩ B = ⋂₀ {A, B} := by
  ext x
  rw [Set.mem_sInter]
  constructor
  · intro hxAB t htAB
    -- htAB : t = A ∨ t = B. `rcases` splits the `∨` into two cases.
    -- Naming each case `rfl` (instead of e.g. `htA`) means: "this is an equation,
    -- substitute it everywhere". So `t` is replaced by `A` in case 1 and by `B`
    -- in case 2, and the goal `x ∈ t` becomes `x ∈ A` / `x ∈ B` — no `rw` needed.
    rcases htAB with rfl | rfl
    · exact hxAB.left
    · exact hxAB.right
  · intro hx
    exact ⟨hx A (Set.mem_insert A {B}),
           hx B (Set.mem_insert_of_mem A (Set.mem_singleton B))⟩

-- One-liner: Mathlib already has this fact as `Set.sInter_pair`.
example (A B : Set U) : A ∩ B = ⋂₀ {A, B} :=
  (Set.sInter_pair A B).symm
