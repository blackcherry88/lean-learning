example (L : Prop) : ¬(L ∧ ¬L) := by
  exact λ (h : L ∧ ¬L) =>
    h.right h.left

-- From ¬S, S → B (ex falso)
example (B S : Prop) (h : ¬S) : S → B := by
  have f : S → B :=
    fun s =>
      have contra : False := h s
      False.elim contra
  exact f

example (B S : Prop) (h : ¬S) : S → B := fun s => absurd s h

example (B S : Prop) (h : ¬S) : S → B := by
  intro s
  exact False.elim (h s)

-- Double negation introduction: P → ¬¬P
example (P : Prop) (p : P) : ¬¬P := by
  exact λ (notp : ¬P) => notp p

example (P : Prop) (p : P) : ¬¬P := fun notp => notp p

example (P : Prop) (p : P) : ¬¬P := by
  intro notp
  exact notp p

example (B S : Prop)(h1 : B → S)(h2: ¬S) : ¬B := by
  exact h2 ∘ h1

example (A : Prop) (h : A → ¬A) : ¬A := by
  exact λa => h a a

example (A P: Prop)(h : ¬(P ∧ A)) : P → ¬A := by
  exact fun p a => h ⟨p, a⟩

example (B C : Prop) (h : ¬(B → C)) : ¬¬B  := by
  exact fun (notb : ¬B) => by
    have notbToc : B → C :=
      fun b => False.elim (notb b)
    exact h notbToc


example (B C : Prop) (h: B → C) : ¬C → ¬B := by
  exact fun (notc :¬C)(b: B) =>
    notc (h b)
