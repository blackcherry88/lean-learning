example (A C I O P S U : Prop)
    (h : ((P ∧ S) ∧ A) ∧ ¬I ∧ (C ∧ ¬O) ∧ ¬U) : A ∧ C ∧ P ∧ S := by
  obtain ⟨⟨hPS, hA⟩, hnI, ⟨hC, hnO⟩, hnU⟩ := h
  constructor
  · exact hA
  · constructor
    · exact hC
    · exact hPS
