import Mathlib

/-!
# Day 18: Family Union

## What `x ∈ ⋃₀ F` means

    x ∈ ⋃₀ F   ↔   ∃ s, s ∈ F ∧ x ∈ s        (Mathlib: `Set.mem_sUnion`)

The two sides are definitionally equal, so you can usually skip the rewrite.

### Intuition: a bag of boxes
`F` is a bag, and each `s ∈ F` is a box of elements.
`⋃₀ F` is what you get by emptying every box onto one pile.
`x` is in the pile **iff it came out of some box**. That box is the witness `s`.
To prove `x ∈ ⋃₀ F` you must point at a box and show two things:
  1. the box is in the bag  (`s ∈ F`)
  2. `x` is in the box      (`x ∈ s`)

### Memory trick: the symbols' shapes match the logic
    ∪  looks like  ∨      x ∈ A ∪ B   ↔  x ∈ A ∨ x ∈ B
    ∩  looks like  ∧      x ∈ A ∩ B   ↔  x ∈ A ∧ x ∈ B
    ⋃₀ is a big ∪, which is a big ∨, which is ∃:   x ∈ ⋃₀ F ↔ ∃ s ∈ F, x ∈ s
    ⋂₀ is a big ∩, which is a big ∧, which is ∀:   x ∈ ⋂₀ F ↔ ∀ s ∈ F, x ∈ s
"Union means in *some* set; intersection means in *every* set."

## Toolbox for `∃`

### Proving `∃` (the `∃` is in the goal): supply a witness, then prove the property
- `exact Exists.intro s ⟨hs, hx⟩`  the explicit constructor
- `exact ⟨s, hs, hx⟩`              anonymous constructor (shorthand for the above)
- `use s`                          fills in the witness and tries to close the rest
- `refine ⟨s, ?_, ?_⟩`             gives the witness and leaves `?_` as new goals
- `exists s`                       like `use`, built into core Lean
- `apply Exists.intro s`           leaves the property as the goal

### Using `∃` (the `∃` is a hypothesis `h`): get the witness and its property
- `obtain ⟨s, hs, hx⟩ := h`        destructure (the most common choice)
- `rcases h with ⟨s, hs, hx⟩`      same thing, and also handles `∨` with `|`
- `rintro ⟨s, hs, hx⟩`             `intro` + `rcases`, when the goal is `_ → _`
- `cases h with | intro s hsx`     core-Lean pattern match
- `Exists.elim h (fun s hsx => _)` term-mode eliminator
- `fun ⟨s, hs, hx⟩ => _`           pattern-matching lambda (term mode)

### Duality: `∃` in a hypothesis behaves like `∀` in the goal
The question to ask is *who picks the object*:

                  in the goal                         in a hypothesis
    ∀ x, P x      `intro x`: you RECEIVE any x        `h a`: you CHOOSE a
    ∃ x, P x      `⟨a, ha⟩`: you CHOOSE a              `obtain ⟨x, hx⟩ := h`: you RECEIVE any x

- `intro` and `obtain` work the same way: each gives you a new variable you know
  nothing about, plus a fact about it. After `obtain ⟨s, hs, hx⟩ := h`, all you
  know about `s` is `hs` and `hx`. You can't decide which set `s` is.
- Building `⟨a, ha⟩` and applying `h a` work the same way: you supply a specific term.
- `∃` in a hypothesis is NOT like `∀` in a hypothesis: you can apply
  `h : ∀ s ∈ F, x ∈ s` to any `s` you like, but `h : ∃ s ∈ F, x ∈ s` gives you
  one `s` you didn't choose.

Why: a hypothesis is the left side of an implication, and
    (∃ x, P x) → Q   ↔   ∀ x, (P x → Q)          (Mathlib: `exists_imp`)
so `obtain ⟨x, hx⟩ := h` does exactly what `intro x hx` does on the right-hand form.

### Unfolding the definition, if you want to see the `∃` explicitly
- `rewrite [Set.mem_sUnion]` (or `rw`), on the goal or `at h`
- `simp only [Set.mem_sUnion]`
-/

example (A : Set U) : ∃ s, s ⊆ A  := by
  exact Exists.intro A (Set.Subset.refl A)

-- Alternative: unfold `⊆` step by step (`s ⊆ A` means `∀ x, x ∈ s → x ∈ A`)
example (A : Set U) : ∃ s, s ⊆ A := by
  refine ⟨A, ?_⟩
  intro x hx
  exact hx

example (A : Set U) (F : Set (Set U)) (h1 : A ∈ F) : A ⊆ ⋃₀ F  := by
  intro x hxA
  -- use A
  exact Exists.intro A ⟨h1, hxA⟩

example (F G : Set (Set U)) (h1 : F ⊆ G) : ⋃₀ F ⊆ ⋃₀ G  := by
  intro x hxF
  obtain ⟨s, hxS⟩ := hxF
  have sinG := h1 hxS.left
  rewrite [Set.mem_sUnion]
  exact Exists.intro s ⟨sinG, hxS.right⟩

example (A B : Set U) : A ∪ B = ⋃₀ {A, B} := by
  ext x
  constructor
  -- (⊆) x ∈ A ∪ B → x ∈ ⋃₀ {A, B}
  · intro hxAB
    rcases hxAB with hxA | hxB
    -- case x ∈ A: pick A as the witness set
    · refine ⟨A, ?_, hxA⟩
      -- goal: A ∈ {A, B}, i.e. A = A ∨ A ∈ {B}
      rewrite [Set.mem_insert_iff]
      exact Or.inl rfl
    -- case x ∈ B: pick B as the witness set
    · refine ⟨B, ?_, hxB⟩
      -- goal: B ∈ {A, B}, i.e. B = A ∨ B = B
      rewrite [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact Or.inr rfl
  -- (⊇) x ∈ ⋃₀ {A, B} → x ∈ A ∪ B
  · intro hxsAB
    -- some set s with s ∈ {A, B} and x ∈ s
    obtain ⟨s, sinAB, xinS⟩ := hxsAB
    -- s ∈ {A, B} means s = A ∨ s = B
    rewrite [Set.mem_insert_iff, Set.mem_singleton_iff] at sinAB
    rcases sinAB with seqA | seqB
    -- case s = A: then x ∈ A
    · rewrite [seqA] at xinS
      exact Or.inl xinS
    -- case s = B: then x ∈ B
    · rewrite [seqB] at xinS
      exact Or.inr xinS

/-
Alternative: `rintro` = `intro` + `rcases` in one step.
It introduces the hypothesis and immediately destructures it with a pattern:
- `(h1 | h2)`   splits an `Or` into two goals (one per case)
- `⟨a, b, c⟩`   splits an `∃` / `And` into its components
- `rfl`         for an equation `s = A`, merges `s` and `A` into one variable
                everywhere (so no `rewrite [seqA] at xinS` is needed).
                Here Lean keeps the name `s` and eliminates `A`.
Patterns nest, e.g. `⟨s, (rfl | rfl), xinS⟩`.
-/
example (A B : Set U) : A ∪ B = ⋃₀ {A, B} := by
  ext x
  constructor
  -- (⊆) `x ∈ A ∪ B` is `x ∈ A ∨ x ∈ B`; split it into two cases
  · rintro (hxA | hxB)
    -- witness A: `A ∈ {A, B}` is `A = A ∨ A ∈ {B}`, left side by rfl
    · exact ⟨A, Or.inl rfl, hxA⟩
    -- witness B: `B ∈ {B}` is `B = B`, right side by rfl
    · exact ⟨B, Or.inr rfl, hxB⟩
  -- (⊇) `x ∈ ⋃₀ {A, B}` is `∃ s, (s = A ∨ s = B) ∧ x ∈ s`
  -- `rfl | rfl` splits the Or and merges s with A (resp. B)
  · rintro ⟨s, (rfl | rfl), xinS⟩
    -- case s = A (A renamed to s): xinS : x ∈ s, goal x ∈ s ∪ B
    · exact Or.inl xinS
    -- case s = B (B renamed to s): xinS : x ∈ s, goal x ∈ A ∪ s
    · exact Or.inr xinS

example : ∃ n : ℕ, n > 5 := by
  -- Current goal: ∃ n : ℕ, n > 5
  apply Exists.intro 10
  -- New goal: 10 > 5
  exact by norm_num

example : ∃ n : ℕ, n > 5 := by
  -- Current goal: ∃ n : ℕ, n > 5
  exact Exists.intro 10 (by norm_num)

example : ∃ n : ℕ, n > 5 := by
  -- Current goal: ∃ n : ℕ, n > 5
  refine ⟨10, ?_⟩
  -- New goal: 10 > 5
  exact by norm_num

/-
Union of families distributes over `∪`:
  ⋃₀ (F ∪ G) = (⋃₀ F) ∪ (⋃₀ G)
Key unfolding: `x ∈ ⋃₀ F` is `∃ t, t ∈ F ∧ x ∈ t`
("x lies in some set t that belongs to the family F").
-/
example (F G : Set (Set U)) : ⋃₀ (F ∪ G) = (⋃₀ F) ∪ (⋃₀ G)  := by
  ext x
  constructor
  -- (⊆) x ∈ ⋃₀ (F ∪ G) → x ∈ ⋃₀ F ∪ ⋃₀ G
  · intro hxFG
    -- hxFG : ∃ t, t ∈ F ∪ G ∧ x ∈ t
    rewrite [Set.mem_sUnion] at hxFG
    -- unpack the witness: t ∈ F ∪ G and x ∈ t
    obtain ⟨t, htFG, htx⟩ := hxFG
    -- t ∈ F ∪ G is t ∈ F ∨ t ∈ G; split into two cases
    rcases htFG with htF | htG
    -- case t ∈ F: the same t shows x ∈ ⋃₀ F, so take the left side
    · have hxF : x ∈ ⋃₀ F := Exists.intro t ⟨htF, htx⟩
      exact Or.inl hxF
    -- case t ∈ G: the same t shows x ∈ ⋃₀ G, so take the right side
    · have hxG : x ∈ ⋃₀ G := Exists.intro t ⟨htG, htx⟩
      exact Or.inr hxG
  -- (⊇) x ∈ ⋃₀ F ∪ ⋃₀ G → x ∈ ⋃₀ (F ∪ G)
  · intro hxFOrG
    -- hxFOrG : x ∈ ⋃₀ F ∨ x ∈ ⋃₀ G; split into two cases
    rcases hxFOrG with hxF | hxG
    -- case x ∈ ⋃₀ F: get t ∈ F with x ∈ t
    · obtain ⟨t, htF, htx⟩ := hxF
      -- t ∈ F gives t ∈ F ∪ G (left side), so t is the witness
      exact Exists.intro t ⟨Or.inl htF, htx⟩
    -- case x ∈ ⋃₀ G: get t ∈ G with x ∈ t
    · obtain ⟨t, htG, htx⟩ := hxG
      -- t ∈ G gives t ∈ F ∪ G (right side), so t is the witness
      exact Exists.intro t ⟨Or.inr htG, htx⟩

/-
Alternative 1: `rintro` patterns.
Destructure the hypothesis as it is introduced, so no separate
`obtain`/`rcases` is needed. Same logic as above, much shorter.
-/
example (F G : Set (Set U)) : ⋃₀ (F ∪ G) = (⋃₀ F) ∪ (⋃₀ G) := by
  ext x
  constructor
  -- (⊆) unpack `∃ t, (t ∈ F ∨ t ∈ G) ∧ x ∈ t` and split the Or in one go
  · rintro ⟨t, (htF | htG), htx⟩
    · exact Or.inl ⟨t, htF, htx⟩
    · exact Or.inr ⟨t, htG, htx⟩
  -- (⊇) split the Or first, then unpack each `∃`
  · rintro (⟨t, htF, htx⟩ | ⟨t, htG, htx⟩)
    · exact ⟨t, Or.inl htF, htx⟩
    · exact ⟨t, Or.inr htG, htx⟩

/-
Alternative 2: two subset proofs + `Set.Subset.antisymm`.
`A ⊆ B` unfolds to `∀ x, x ∈ A → x ∈ B`, so each half starts with
`intro x hx`. This mirrors the paper proof "show ⊆ both ways".
-/
example (F G : Set (Set U)) : ⋃₀ (F ∪ G) = (⋃₀ F) ∪ (⋃₀ G) := by
  apply Set.Subset.antisymm
  -- (⊆)
  · intro x ⟨t, htFG, htx⟩
    rcases htFG with htF | htG
    · exact Or.inl ⟨t, htF, htx⟩
    · exact Or.inr ⟨t, htG, htx⟩
  -- (⊇)
  · intro x hx
    rcases hx with ⟨t, htF, htx⟩ | ⟨t, htG, htx⟩
    · exact ⟨t, Or.inl htF, htx⟩
    · exact ⟨t, Or.inr htG, htx⟩


/-
Alternative 4: term mode (no tactics).
`Set.ext` needs `∀ x, x ∈ A ↔ x ∈ B`; build each direction as a function.
Anonymous-constructor patterns `fun ⟨t, h1, h2⟩ => ...` destructure `∃`/`∧`,
and `Or.elim` handles the two cases of an Or.
-/
example (F G : Set (Set U)) : ⋃₀ (F ∪ G) = (⋃₀ F) ∪ (⋃₀ G) :=
  Set.ext fun _ =>
    ⟨fun ⟨t, htFG, htx⟩ =>
        htFG.elim (fun htF => Or.inl ⟨t, htF, htx⟩) (fun htG => Or.inr ⟨t, htG, htx⟩),
     fun h =>
        h.elim (fun ⟨t, htF, htx⟩ => ⟨t, Or.inl htF, htx⟩)
               (fun ⟨t, htG, htx⟩ => ⟨t, Or.inr htG, htx⟩)⟩


example (A : Set U) (F : Set (Set U)) : ⋃₀ F ⊆ A ↔ ∀ s ∈ F, s ⊆ A  := by
  constructor
  -- (→)
  · intro hFA s hs x hxs
    have hxF : x ∈ ⋃₀ F := Exists.intro s ⟨hs, hxs⟩
    exact hFA hxF
  -- (←)
  · intro h x hx
    obtain ⟨s, hs, hxs⟩ := hx
    exact h s hs hxs

example (A : Set U) (F : Set (Set U)) : A ∩ (⋃₀ F) = ⋃₀ {s | ∃ u ∈ F, s = A ∩ u}  := by
  apply Set.Subset.antisymm
  -- (⊆)
  · intro x ⟨hxa, hxF⟩
    obtain ⟨s, ⟨hsF, hxs⟩⟩ := hxF
    have xinAS : x ∈ A ∩ s := (Set.mem_inter_iff x A s).mpr ⟨hxa, hxs⟩
    rewrite [Set.mem_sUnion]
    -- goal: ∃ t ∈ {s | ∃ u ∈ F, s = A ∩ u}, x ∈ t
    -- witness is A ∩ s (not s); it's in the family because s ∈ F
    -- membership `A ∩ s ∈ {s | ∃ u ∈ F, s = A ∩ u}` unfolds to
    --   ∃ u ∈ F, A ∩ s = A ∩ u
    -- pick u := s, give hsF : s ∈ F, then we must prove `A ∩ s = A ∩ s`.
    -- `rfl` (reflexivity) proves exactly that: anything equals itself.
    exact ⟨A ∩ s, ⟨s, hsF, rfl⟩, xinAS⟩
  -- (⊇)
  · intro x hx
    -- hx : ∃ t ∈ {s | ∃ u ∈ F, s = A ∩ u}, x ∈ t
    -- destructuring gives t, u, huF : u ∈ F, and an equation `t = A ∩ u`.
    -- Writing `rfl` in the pattern (instead of a name like `heq`) tells Lean
    -- to *use* that equation immediately: it substitutes `A ∩ u` for `t`
    -- everywhere, so `t` disappears and hxt becomes `x ∈ A ∩ u`.
    -- (Without it we'd get `heq : t = A ∩ u` and need `rw [heq] at hxt`.)
    obtain ⟨t, ⟨u, huF, rfl⟩, hxt⟩ := hx
    -- exact ⟨hxt.1, ⟨u, huF, hxt.2⟩⟩
