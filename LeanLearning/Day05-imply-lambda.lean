example (P C : Prop)(p: P)(bakery_service: P → C) : C := by
  exact bakery_service p

example (C : Prop) : C → C := by
  exact λ h ↦ h

example (I S : Prop) : I ∧ S → S ∧ I  := by
  exact λ h ↦ ⟨h.right, h.left⟩

example (C A S : Prop) (h1 : C → A) (h2 : A → S) : C → S := by
  exact h2 ∘ h1

example (P Q R S T U: Prop) (p : P) (h1 : P → Q) (h2 : Q → R) (h3 : Q → T) (h4 : S → T) (h5 : T → U) : U  := by
  exact h5 (h3 (h1 p))

example (C D S: Prop) (h : C ∧ D → S) : C → D → S  := by
 exact λ c d ↦ h ⟨c, d⟩

example (C D S: Prop) (h : C → D → S) : C ∧ D → S  := by
 exact λ c_d ↦ h c_d.left c_d.right

example (C D S : Prop) (h : (S → C) ∧ (S → D)) : S → C ∧ D  := by
  exact λ s ↦ ⟨h.left s, h.right s⟩

example (R S : Prop) : R → (S → R) ∧ (¬S → R) := by
  exact λ r ↦ ⟨λ _ ↦ r, λ _ ↦ r⟩

example (R S : Prop) : R → (S → R) ∧ (¬S → R) := by
  intro r
  have left (_ : S) := r
  have right (_ : ¬S) := r
  exact ⟨left, right⟩
