import Mathlib.Tactic.Tauto

example (P Q R S : Prop)
  (h1 : R ↔ S)
  (h2 : ¬((P → Q ∨ ¬S) ∧ (S ∨ P → ¬Q) → (S → Q)) ↔ P ∧ Q ∧ ¬S)
  : ¬((P → Q ∨ ¬R) ∧ (R ∨ P → ¬Q) → (R → Q)) ↔ P ∧ Q ∧ ¬R := by
  constructor
  · intro hn
    apply (fun h3 : P ∧ Q ∧ ¬S =>
      And.intro h3.1 (And.intro h3.2.1 (fun hr => h3.2.2 (h1.mp hr))))
    apply h2.mp
    intro h
    apply hn
    intro hab hr
    cases hab with
    | intro ha hb =>
      apply h
      · constructor
        · intro hp
          cases ha hp with
          | inl hq => left; assumption
          | inr hnr => right; intro hs; apply hnr; apply h1.mpr; assumption
        · intro hsp
          apply hb
          cases hsp with
          | inl hs => left; apply h1.mpr; assumption
          | inr hp => right; assumption
      · apply h1.mp
        assumption
  · intro hpqr
    cases hpqr with
    | intro hp hrest =>
      cases hrest with
      | intro hq hnr =>
        intro h
        apply h2.mpr (And.intro hp (And.intro hq (fun hs => hnr (h1.mpr hs))))
        intro hab hs
        cases hab with
        | intro ha hb =>
          apply h
          · constructor
            · intro hp'
              cases ha hp' with
              | inl hq' => left; assumption
              | inr hns => right; intro hr; apply hns; apply h1.mp; assumption
            · intro hrp
              apply hb
              cases hrp with
              | inl hr => left; apply h1.mp; assumption
              | inr hp' => right; assumption
          · apply h1.mpr; assumption

example (P Q R : Prop) : (P ∧ Q ↔ R ∧ Q) ↔ (Q → (P ↔ R)) := by
  constructor
  · -- (→) assume P ∧ Q ↔ R ∧ Q and Q, show P ↔ R
    intro pqrq q
    constructor
    · intro p
      exact (pqrq.mp ⟨p, q⟩).left
    · intro r
      exact (pqrq.mpr ⟨r, q⟩).left
  · -- (←) assume Q → (P ↔ R), show P ∧ Q ↔ R ∧ Q
    intro qpr
    constructor
    · intro pq
      have pr := qpr pq.right
      have r := pr.mp pq.left
      exact ⟨r, pq.right⟩
    · intro ⟨r, q⟩
      have pr := qpr q
      have p := pr.mpr r
      exact ⟨p, q⟩

-- Simplified: bullets, anonymous constructors, pattern-matching lambdas
example (P Q R : Prop) : (P ∧ Q ↔ R ∧ Q) ↔ (Q → (P ↔ R)) := by
  constructor
  · intro h q
    exact ⟨fun p => (h.mp ⟨p, q⟩).1, fun r => (h.mpr ⟨r, q⟩).1⟩
  · intro h
    exact ⟨fun ⟨p, q⟩ => ⟨(h q).mp p, q⟩, fun ⟨r, q⟩ => ⟨(h q).mpr r, q⟩⟩

-- Pure term mode
example (P Q R : Prop) : (P ∧ Q ↔ R ∧ Q) ↔ (Q → (P ↔ R)) :=
  ⟨fun h q => ⟨fun p => (h.mp ⟨p, q⟩).1, fun r => (h.mpr ⟨r, q⟩).1⟩,
   fun h => ⟨fun ⟨p, q⟩ => ⟨(h q).mp p, q⟩, fun ⟨r, q⟩ => ⟨(h q).mpr r, q⟩⟩⟩

-- Automation (Mathlib)
example (P Q R : Prop) : (P ∧ Q ↔ R ∧ Q) ↔ (Q → (P ↔ R)) := by tauto
