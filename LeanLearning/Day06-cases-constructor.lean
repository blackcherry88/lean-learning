example (A C I O P S U : Prop)
    (h : ((P ∧ S) ∧ A) ∧ ¬I ∧ (C ∧ ¬O) ∧ ¬U) : A ∧ C ∧ P ∧ S := by
  cases h with
  | intro h1 h2 =>                 -- h1 : (P ∧ S) ∧ A,  h2 : ¬I ∧ (C ∧ ¬O) ∧ ¬U
    cases h1 with
    | intro hPS hA =>              -- hPS : P ∧ S,  hA : A
      cases h2 with
      | intro hnI h3 =>            -- hnI : ¬I,  h3 : (C ∧ ¬O) ∧ ¬U
        cases h3 with
        | intro h4 hnU =>          -- h4 : C ∧ ¬O,  hnU : ¬U
          cases h4 with
          | intro hC hnO =>        -- hC : C,  hnO : ¬O
            constructor            -- goals: A, then C ∧ P ∧ S
            · exact hA
            · constructor          -- goals: C, then P ∧ S
              · exact hC
              · exact hPS
