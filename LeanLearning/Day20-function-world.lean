/-!
# Day 20: Function World

Levels: count the "→ F" layers on top of V.
  L0 = V,  L1 = V → F,  L2 = L1 → F,  L3 = L2 → F,  L4 = L3 → F

Intuition: each `apply h` + `intro g` peels off two F's.
Keep peeling until the goal is something you already have.
-/

-- L4 → L2: works (even gap)
example {F V : Type} : ((((V → F) → F) → F) → F) → ((V → F) → F) := by
  intro h4 f        -- h4 : L4,  f : L1,  goal: F
  apply h4          -- goal: L3
  intro g           -- g : L2      (two F's gone: 4 → 2)
  apply g           -- goal: L1
  exact f           -- f : L1, match

-- Same proof as a term. `g` is just the name for the input of the function h4 wants.
-- `fun g => g f` is f wrapped up two levels (L1 → L3), exactly what h4 eats.
example {F V : Type} : ((((V → F) → F) → F) → F) → ((V → F) → F) :=
  fun h4 f => h4 (fun g => g f)

-- L3 → L2: NOT provable (odd gap).
-- Peeling from h3 goes 3 → 1, and the goal ends at L0 = V, which we never have.
-- Counterexample: V := Empty, F := Empty makes L3 inhabited but L2 empty.
example : (∀ F V : Type, (((V → F) → F) → F) → ((V → F) → F)) → False :=
  fun h => nomatch h Empty Empty (fun g => g (fun e => e)) (fun e => e)
