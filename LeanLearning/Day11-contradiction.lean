example (P Q : Prop)(h'₁ : ¬P) : P → Q  := by
  intro p
  contradiction

example (P : Prop) (h'₁ : P) : ¬¬P := by
  intro hnp
  exfalso          -- no effect, goal is still False
  exact hnp h'₁

example (P : Prop) : ¬(P ∧ ¬P)  := by
  intro ⟨l, r⟩
  apply r
  assumption
