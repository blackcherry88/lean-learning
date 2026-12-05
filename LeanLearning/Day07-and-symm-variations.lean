-- Day 07: ways to prove P ∧ Q → Q ∧ P

-- 1. Original: cases twice, one per goal
example (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro h
  constructor
  cases h
  assumption
  cases h
  assumption

-- 2. cases once, then `<;>` runs assumption on both goals from constructor
example (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro h
  cases h
  constructor <;> assumption

-- 3. cases once, then a bullet `·` for each goal from constructor
example (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro h
  cases h
  constructor
  · assumption   -- goal: Q
  · assumption   -- goal: P

-- 4. Name the parts in cases, then use exact in each bullet
example (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro h
  cases h with
  | intro hp hq =>
    constructor
    · exact hq
    · exact hp

-- 5. Destructure while introducing, then constructor with bullets.
--    Note: `intro hp hq` does NOT work here. The goal has one arrow,
--    so intro takes one hypothesis (hp : P ∧ Q). Use ⟨hp, hq⟩ to split it.
example (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro ⟨hp, hq⟩
  constructor
  · exact hq
  · exact hp

-- 6. Destructure while introducing, then build the pair with ⟨_, _⟩
example (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro ⟨hp, hq⟩
  exact ⟨hq, hp⟩

-- 7. Term mode: a lambda with pattern matching, no tactics
example (P Q : Prop) : P ∧ Q → Q ∧ P := fun ⟨hp, hq⟩ => ⟨hq, hp⟩

-- 8. Library lemma
example (P Q : Prop) : P ∧ Q → Q ∧ P := And.symm


-- Day 07 (part 2): ways to prove Q → (P → Q) ∧ (¬P → Q)
-- Idea: if we already have q : Q, then any implication ending in Q
-- is proved by ignoring its argument and returning q.

-- 1. Original: one step at a time
example (P Q : Prop) : Q → (P → Q) ∧ (¬P → Q) := by
  intro q
  constructor
  intro p
  assumption
  intro notP
  assumption

-- 2. Same steps, with a bullet `·` for each goal from constructor
example (P Q : Prop) : Q → (P → Q) ∧ (¬P → Q) := by
  intro q
  constructor
  · intro p      -- goal: Q
    exact q
  · intro notP   -- goal: Q
    exact q

-- 3. `<;>` runs the same tactics on both goals from constructor.
--    `_` means "introduce it, but I don't need a name".
example (P Q : Prop) : Q → (P → Q) ∧ (¬P → Q) := by
  intro q
  constructor <;> intro _ <;> exact q

-- 4. Each goal is an implication, so give a lambda directly
example (P Q : Prop) : Q → (P → Q) ∧ (¬P → Q) := by
  intro q
  constructor
  · exact fun _ => q
  · exact fun _ => q

-- 5. Build the pair in one shot with ⟨_, _⟩
example (P Q : Prop) : Q → (P → Q) ∧ (¬P → Q) := by
  intro q
  exact ⟨fun _ => q, fun _ => q⟩

-- 6. Term mode: no tactics at all
example (P Q : Prop) : Q → (P → Q) ∧ (¬P → Q) :=
  fun q => ⟨fun _ => q, fun _ => q⟩

-- 7. Library: `Function.const β q` is the function that ignores
--    its β argument and returns q
example (P Q : Prop) : Q → (P → Q) ∧ (¬P → Q) :=
  fun q => ⟨Function.const P q, Function.const (¬P) q⟩

-- 8. Automation: simp rewrites with q (Q becomes True), and
--    (P → True) ∧ (¬P → True) simplifies to True
example (P Q : Prop) : Q → (P → Q) ∧ (¬P → Q) := by
  intro q
  simp [q]
