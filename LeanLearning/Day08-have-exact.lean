-- Day 08: prove (P ∧ Q ↔ R ∧ Q) ↔ (Q → (P ↔ R)) using only `have` and `exact`
--
-- Precedence: `→` binds tighter than `↔`, so the goal reads
--   (P ∧ Q ↔ R ∧ Q) ↔ (Q → (P ↔ R))
-- Lambda syntax: `fun x => …` or `λ x => …` (also `↦`). `→` and `⇒` are
-- NOT allowed after a lambda variable; `→` is only for types like `P → R`.

-- 1. Lambda-style `have`: each direction is a `fun` with nested `have`s
example (P Q R : Prop): (P ∧ Q ↔ R ∧ Q) ↔ Q → (P ↔ R)  := by
  have forward : (P ∧ Q ↔ R ∧ Q) → Q → (P ↔ R) :=
    fun h hq =>
      have pr : P → R := fun hp => (h.mp ⟨hp, hq⟩).left
      have rp : R → P := fun hr => (h.mpr ⟨hr, hq⟩).left
      ⟨pr, rp⟩
  have backward : (Q → (P ↔ R)) → (P ∧ Q ↔ R ∧ Q) :=
    fun h =>
      have pqrq : P ∧ Q → R ∧ Q := fun hpq => ⟨(h hpq.right).mp hpq.left, hpq.right⟩
      have rqpq : R ∧ Q → P ∧ Q := fun hrq => ⟨(h hrq.right).mpr hrq.left, hrq.right⟩
      ⟨pqrq, rqpq⟩
  exact ⟨forward, backward⟩

-- 2. `have` with arguments before the colon (no `fun` needed)
--    Fixes from my first attempt:
--      - `have fun forward(h q) =>`  →  `have forward (h : …) (q : Q) : … :=`
--      - `λ p → …`                   →  `fun p => …`
--      - `h.mp p ∧ q`                →  `h.mp ⟨p, q⟩`  (∧ is a type; ⟨p, q⟩ is the proof)
--      - backward gets no `q` argument; take it from `pq.right`
--      - `h` is a function `Q → (P ↔ R)`, so apply it first: `(h pq.right).mp`
example (P Q R : Prop): (P ∧ Q ↔ R ∧ Q) ↔ Q → (P ↔ R)  := by
  have forward (h : P ∧ Q ↔ R ∧ Q) (q : Q) : P ↔ R :=
    ⟨fun p => (h.mp ⟨p, q⟩).left, fun r => (h.mpr ⟨r, q⟩).left⟩
  have backward (h : Q → (P ↔ R)) : P ∧ Q ↔ R ∧ Q :=
    ⟨fun pq => ⟨(h pq.right).mp pq.left, pq.right⟩,
     fun rq => ⟨(h rq.right).mpr rq.left, rq.right⟩⟩
  exact ⟨forward, backward⟩
