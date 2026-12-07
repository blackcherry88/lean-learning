example (P Q : Prop)(h : P) : P ∨ Q  := by
  left
  assumption

example (P Q R : Prop)(h1 : Q → P)(h2 : R → P)(h3 : Q ∨ R) : P  := by
  cases h3 with
   | inl q => exact h1 q
   | inr r => exact h2 r
