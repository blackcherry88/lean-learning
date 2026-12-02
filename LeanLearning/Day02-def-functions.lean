import Mathlib

/-!
# Day 2: Lean type
-/

def double (n : ℕ) : ℕ := 2 * n
#eval double 2
#eval double 4

def add (a b : ℕ) : ℕ := a + b
#check add 2

#eval (fun x => x * x) 7
#eval [1, 2, 3].map double
#eval "Lean" ++ " 4"
#eval if 3 < 5 then "yes" else "no"

#eval double 5
#check double 5

def square (x : ℕ) : ℕ := x * x
#eval square 7

def isEven (x : ℕ) : Bool := if x % 2 == 1 then false else true
#eval isEven 10
#eval isEven 7

#check fun (x : ℕ) (y : ℕ) => x + y
