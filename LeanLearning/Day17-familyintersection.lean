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

-- x is in every set of F ∪ G  ↔  x is in every set of F and in every set of G.
example (F G : Set (Set U)) : ⋂₀ (F ∪ G) = (⋂₀ F) ∩ (⋂₀ G) := by
  ext x
  constructor
  -- (→) x is in every set of F ∪ G, so it's in every set of F and every set of G.
  · intro h
    rewrite [Set.mem_sInter] at h   -- h : ∀ t ∈ F ∪ G, x ∈ t
    -- Any t ∈ F is also in F ∪ G (left side of the ∨).
    have xinF : x ∈ ⋂₀ F := by
      intro t tinF
      have tinFG : t ∈ F ∪ G := Or.inl tinF
      exact h t tinFG
    -- Any t ∈ G is also in F ∪ G (right side of the ∨).
    have xinG : x ∈ ⋂₀ G := by
      intro t tinG
      have tinFG : t ∈ F ∪ G := Or.inr tinG
      exact h t tinFG
    exact ⟨xinF, xinG⟩
  -- (←) Any t ∈ F ∪ G comes from F or from G; either way x ∈ t.
  · intro ⟨xinF, xinG⟩
    intro t tinFG
    rcases tinFG with tinF | tinG
    · exact xinF t tinF
    · exact xinG t tinG

-- Alternative: same proof, compressed with term-mode `have`s and `rintro`.
example (F G : Set (Set U)) : ⋂₀ (F ∪ G) = (⋂₀ F) ∩ (⋂₀ G) := by
  ext x
  constructor
  -- (→) Every t ∈ F is also in F ∪ G (Or.inl); same for G (Or.inr).
  · intro hFG
    have hF : x ∈ ⋂₀ F := fun t htF => hFG t (Or.inl htF)
    have hG : x ∈ ⋂₀ G := fun t htG => hFG t (Or.inr htG)
    exact ⟨hF, hG⟩
  -- (←) Any t ∈ F ∪ G comes from F or from G; either way x ∈ t.
  · rintro ⟨hF, hG⟩ t (htF | htG)
    · exact hF t htF
    · exact hG t htG

example (A : Set U) (F : Set (Set U)) : A ⊆ ⋂₀ F ↔ ∀ s ∈ F, A ⊆ s  := by
  constructor
  -- (→) If A ⊆ ⋂₀ F, then each x ∈ A lies in every member of F, in particular in s.
  · intro hA s hsF x hxA
    have hxF : x ∈ ⋂₀ F := hA hxA
    rewrite [Set.mem_sInter] at hxF   -- hxF : ∀ t ∈ F, x ∈ t
    have hxs : x ∈ s := hxF s hsF
    exact hxs
  -- (←) If A ⊆ s for every s ∈ F, then each x ∈ A lies in every t ∈ F.
  · intro hAs x hxA
    rewrite [Set.mem_sInter]           -- goal : ∀ t ∈ F, x ∈ t
    intro t htF
    have hAt : A ⊆ t := hAs t htF
    exact hAt hxA

-- Alternative 1: term mode. Both directions are just lambdas;
-- `x ∈ ⋂₀ F` unfolds definitionally to `∀ t ∈ F, x ∈ t`, so no rewrite is needed.
example (A : Set U) (F : Set (Set U)) : A ⊆ ⋂₀ F ↔ ∀ s ∈ F, A ⊆ s :=
  ⟨fun hA s hsF _x hxA => hA hxA s hsF,
   fun hAs _x hxA t htF => hAs t htF hxA⟩

-- Alternative 2: tactic mode without `rewrite`, relying on definitional unfolding.
example (A : Set U) (F : Set (Set U)) : A ⊆ ⋂₀ F ↔ ∀ s ∈ F, A ⊆ s := by
  constructor
  · intro hA s hsF x hxA
    exact hA hxA s hsF
  · intro hAs x hxA t htF
    exact hAs t htF hxA

-- Alternative 3: Mathlib already has this lemma.
example (A : Set U) (F : Set (Set U)) : A ⊆ ⋂₀ F ↔ ∀ s ∈ F, A ⊆ s :=
  Set.subset_sInter_iff

-- Alternative 4: let `simp` / `aesop` find it.
example (A : Set U) (F : Set (Set U)) : A ⊆ ⋂₀ F ↔ ∀ s ∈ F, A ⊆ s := by
  simp

example (A : Set U) (F : Set (Set U)) : A ⊆ ⋂₀ F ↔ ∀ s ∈ F, A ⊆ s := by
  aesop

example (A : Set U) (F G : Set (Set U)) (h1 : ∀ s ∈ F, A ∪ s ∈ G) : ⋂₀ G ⊆ A ∪ (⋂₀ F)  := by
  intro x hxG
  by_cases xinA : x ∈ A
  · exact Or.inl xinA
  · have hsF : x ∈ ⋂₀ F := by
      intro t htF
      have hAUT : A ∪ t ∈ G := h1 t htF
      have hxAUT : x ∈ A ∪ t := hxG (A ∪ t) hAUT
      -- x ∉ A means x ∈ Aᶜ, so x ∈ Aᶜ ∩ (A ∪ t).
      have h : x ∈ Aᶜ ∩ (A ∪ t) := ⟨xinA, hxAUT⟩
      -- Aᶜ ∩ (A ∪ t) = (Aᶜ ∩ A) ∪ (Aᶜ ∩ t) = ∅ ∪ (Aᶜ ∩ t) = Aᶜ ∩ t
      rw [Set.inter_union_distrib_left, Set.compl_inter_self, Set.empty_union] at h
      exact h.right
    exact Or.inr hsF


-- Alternative 1: split `x ∈ A ∪ t` with `rcases` directly; the `x ∈ A` case contradicts `x ∉ A`.
example (A : Set U) (F G : Set (Set U)) (h1 : ∀ s ∈ F, A ∪ s ∈ G) : ⋂₀ G ⊆ A ∪ (⋂₀ F) := by
  intro x hxG
  by_cases xinA : x ∈ A
  · exact Or.inl xinA
  · right
    intro t htF
    rcases hxG (A ∪ t) (h1 t htF) with hxA | hxT
    · exact absurd hxA xinA
    · exact hxT

-- Alternative 2: contradiction on the whole goal.
-- If x ∉ A ∪ ⋂₀ F, then x ∉ A and some t ∈ F misses x; but x ∈ A ∪ t.
example (A : Set U) (F G : Set (Set U)) (h1 : ∀ s ∈ F, A ∪ s ∈ G) : ⋂₀ G ⊆ A ∪ (⋂₀ F) := by
  intro x hxG
  by_contra h
  rw [Set.mem_union, not_or, Set.mem_sInter] at h
  push Not at h                               -- h : x ∉ A ∧ ∃ t ∈ F, x ∉ t
  obtain ⟨xninA, t, htF, xnint⟩ := h
  rcases hxG (A ∪ t) (h1 t htF) with hxA | hxT
  · exact xninA hxA
  · exact xnint hxT

-- Alternative 3: turn `x ∈ A ∨ x ∈ ⋂₀ F` into `x ∉ A → x ∈ ⋂₀ F`, then case on `x ∈ A ∪ t`.
example (A : Set U) (F G : Set (Set U)) (h1 : ∀ s ∈ F, A ∪ s ∈ G) : ⋂₀ G ⊆ A ∪ (⋂₀ F) := by
  intro x hxG
  rw [Set.mem_union, or_iff_not_imp_left]   -- goal : x ∉ A → x ∈ ⋂₀ F
  intro xinA t htF                          -- goal : x ∈ t
  have hxAUT : x ∈ A ∪ t := hxG (A ∪ t) (h1 t htF)
  rw [Set.mem_union] at hxAUT               -- hxAUT : x ∈ A ∨ x ∈ t
  cases hxAUT with
  | inl hxA =>
    -- x ∈ A and x ∉ A give False; from False anything follows.
    have hFalse : False := xinA hxA
    exact False.elim hFalse
  | inr hxT =>
    -- This case is exactly the goal.
    exact hxT

-- Alternative 4: term mode version of Alternative 3.
example (A : Set U) (F G : Set (Set U)) (h1 : ∀ s ∈ F, A ∪ s ∈ G) : ⋂₀ G ⊆ A ∪ (⋂₀ F) :=
  fun _x hxG => or_iff_not_imp_left.mpr fun xinA t htF =>
    (hxG (A ∪ t) (h1 t htF)).elim (fun hxA => absurd hxA xinA) id

-- Alternative 5: pure set algebra, no elements.
-- ⋂₀ G ⊆ ⋂ s ∈ F, (A ∪ s)  (each A ∪ s is in G)  =  A ∪ ⋂₀ F  (∪ distributes over ⋂).
example (A : Set U) (F G : Set (Set U)) (h1 : ∀ s ∈ F, A ∪ s ∈ G) : ⋂₀ G ⊆ A ∪ (⋂₀ F) :=
  calc ⋂₀ G ⊆ ⋂ s ∈ F, A ∪ s := Set.subset_iInter₂ fun s hs => Set.sInter_subset_of_mem (h1 s hs)
    _ = A ∪ ⋂₀ F := by rw [Set.sInter_eq_biInter, Set.union_iInter₂]
