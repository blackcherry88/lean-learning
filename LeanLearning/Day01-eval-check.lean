import Mathlib

/-!
# Day 1: First steps in Lean

Evaluating expressions, checking types, and a first proof.
-/

#eval 2 + 3
#eval 2 ^ 100
#check 2 + 3
#check (2 : ℝ) + 3
#eval 7/2
#eval 7 - 2
#eval (7: ℤ) - 10
#check Nat.add_comm

example : 2 + 3 = 5 := by norm_num   -- your first proof
example : (2 : ℝ) ^ 10 = 1024 := by norm_num
