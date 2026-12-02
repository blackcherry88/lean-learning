example (A C I O P S U : Prop)
    (h : ((P ∧ S) ∧ A) ∧ ¬I ∧ (C ∧ ¬O) ∧ ¬U) : A ∧ C ∧ P ∧ S := by
  obtain ⟨⟨⟨hP, hS⟩, hA⟩, _, ⟨hC, _⟩, _⟩ := h
  exact ⟨hA, hC, hP, hS⟩
