/-!
# Day 20: Function World

Read `V → F` as "a function that turns a `V` into an `F`".
(If `F` is `False`, `V → F` is just `¬V`, so this example says `¬¬¬¬V → ¬¬V`.)
-/

example {F V : Type} : ((((V → F) → F) → F) → F) → ((V → F) → F) := by
  intro h4 f        -- h4 : (((V → F) → F) → F) → F,  f : V → F,  goal: F
  apply h4          -- goal: ((V → F) → F) → F
  intro g           -- g : (V → F) → F,  goal: F
  apply g           -- goal: V → F
  exact f           -- f is exactly a V → F

/-
Same proof as a single term. How to come up with it:

1. After taking h4 and f, we need to produce an F.
     h4 : (((V → F) → F) → F) → F
     f  : V → F
2. Who can output an F? f needs a V, which we don't have.
   So h4 is the only option: we'll write `h4 (something)`.
3. h4 wants an argument of type ((V → F) → F) → F.
   That type has an arrow, so it is a function we must BUILD.
4. To build a function we write `fun g => ...`.
   We don't find g anywhere. It is just the name we give to the input,
   like `intro g`. Its type comes from the arrow: g : (V → F) → F.
5. Inside, we need an F. g eats a V → F and gives F,
   and we have f : V → F. So `g f : F`.

Read it as: "given h4 and f, call h4 with the function
             that takes any g and applies it to f."

  tactic               term piece
  ------               ----------
  intro h4 f           fun h4 f =>
  apply h4             h4 (...)
  intro g              fun g =>
  apply g; exact f     g f

Rule of thumb: when the goal is `A → B`, write `fun a => ...`
(or `intro a`) and name the input whatever you like.

How to read off g's type (the "shape" of g):

  Split a type at its OUTERMOST arrow, the one not inside any parentheses.
  Left side = input, right side = output.

      ((V → F) → F)  →  F
      └─── input ──┘     └ output

  So a function of this type takes an input of type (V → F) → F.
  That input is g.

  Another way: each layer just adds "→ F" to the previous one.

      A := V → F          f : A                  (we have this)
      B := A → F          g : B                  (the input we name)
      C := B → F          what h4 wants          (we build this)
      h4 : C → F

  h4 needs a C. C = B → F, so we write `fun (g : B) => ...`.
  g : B = A → F, so g needs an A. f is an A, so the answer is `g f`.

Mental model: levels (count the "→ F" layers on top of V)

      L0 = V
      L1 = V → F          f  : L1
      L2 = L1 → F         g  : L2
      L3 = L2 → F
      L4 = L3 → F         h4 : L4

  The theorem is just  L4 → L2.

  Picture 1: a staircase. Each tactic steps down one level,
  alternating between "I need" and "I have":

      apply h4   → need L3
      intro g    → have L2
      apply g    → need L1
      exact f    → have L1   match, done

  Walk down from h4 (level 4) until you hit something you hold (f, level 1).
  3 steps, so 3 F's peel off.

  Picture 2: wrapping is free (go UP two levels).
      any  x : X  gives  fun k => k x : (X → F) → F
      "I have x. Hand me anything that uses an X, and I'll give it my x."

  f is at L1, h4 wants L3, gap = 2, so wrap f once:
      fun g => g f : L3
  then feed it to h4:
      h4 (fun g => g f)
         └ f lifted to L3 ┘
-/
example {F V : Type} : ((((V → F) → F) → F) → F) → ((V → F) → F) :=
  fun h4 f => h4 (fun g => g f)
