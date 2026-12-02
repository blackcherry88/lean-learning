#check 2 + 2 = 4

theorem two_add_two: 2 + 2 = 4 := rfl

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
