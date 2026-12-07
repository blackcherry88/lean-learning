example (C O : Prop)(h : C ∨ O) : O ∨ C  := by
  exact Or.elim h Or.inr Or.inl

example (C O: Prop)(h : C ∨ O) : O ∨ C := by
  cases h with
   | inl c => exact Or.inr c
   | inr o => exact Or.inl o

example (G H U : Prop)(h : G ∧ (H ∨ U)) : (G ∧ H) ∨ (G ∧ U)  := by
  have g : G := h.left
  have hu : H ∨ U := h.right

  have fgh : H → (G ∧ H) ∨ (G ∧ U) :=
  λ h => Or.inl ⟨g, h⟩

  have fgu : U → (G ∧ H) ∨ (G ∧ U) :=
  λ u => Or.inr ⟨g, u⟩

  exact Or.elim hu fgh fgu

example (I K P : Prop)(h : K → P) : K ∨ I → I ∨ P  := by
  exact fun (kori : K ∨ I ) => by
    have ktoip : K → I ∨ P :=
      fun k => Or.inr (h k)
    exact Or.elim kori ktoip Or.inl
