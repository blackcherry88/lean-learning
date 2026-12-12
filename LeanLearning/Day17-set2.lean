import Mathlib

/-!
# Day 17: Set
-/

theorem compl_union (A B : Set U) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ  := by
  ext x
  constructor
  · -- (→) x ∉ A ∪ B  ⟹  x ∉ A ∧ x ∉ B
    rewrite [Set.mem_compl_iff, Set.mem_inter_iff]
    intro h
    have xnotinA : x ∉ A := by
      intro hA
      have xinAB : x ∈ A ∪ B := Or.inl hA
      exact h xinAB
    have xnotinB : x ∉ B := by
      intro hB
      have xinAB : x ∈ A ∪ B := Or.inr hB
      exact h xinAB
    exact ⟨xnotinA, xnotinB⟩
  · -- (←) x ∉ A ∧ x ∉ B  ⟹  x ∉ A ∪ B
    rewrite [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_compl_iff, Set.mem_compl_iff]
    intro ⟨hnA, hnB⟩ hAB
    cases hAB with
    | inl hA => exact hnA hA
    | inr hB => exact hnB hB

theorem inter_distrib_left (A B C : Set U) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)  := by
  ext x
  constructor
  · -- (→) x ∈ A ∧ (x ∈ B ∨ x ∈ C)  ⟹  (x ∈ A ∧ x ∈ B) ∨ (x ∈ A ∧ x ∈ C)
    rintro ⟨ha, hb | hc⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hc⟩
  · -- (←) (x ∈ A ∧ x ∈ B) ∨ (x ∈ A ∧ x ∈ C)  ⟹  x ∈ A ∧ (x ∈ B ∨ x ∈ C)
    rintro (⟨ha, hb⟩ | ⟨ha, hc⟩)
    · exact ⟨ha, Or.inl hb⟩
    · exact ⟨ha, Or.inr hc⟩
