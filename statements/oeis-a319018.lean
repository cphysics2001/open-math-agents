import Mathlib.Data.Set.Basic

/-!
# OEIS A319018 — knight-move cellular automaton

Bradley Klee conjectures that the cells first lit at generation `2^k + 1` lie
exactly where four specified lines meet the circle of squared radius `5 * 4^k`.
The unique seed is at the origin in generation 1, as in OEIS A319018.

Source: https://oeis.org/A319018 (comment of December 16, 2018)
Credit: @cphysics2001
-/

namespace OMA.S_oeis_a319018

/-- The two cells are a knight's move apart on the square lattice. -/
def knight (p q : ℤ × ℤ) : Prop :=
  let dx := (p.1 - q.1).natAbs
  let dy := (p.2 - q.2).natAbs
  (dx = 1 ∧ dy = 2) ∨ (dx = 2 ∧ dy = 1)

/-- Previously lit cells persist. A dark cell lights if it has exactly one lit neighbor. -/
def lit : ℕ → Set (ℤ × ℤ)
  | 0 => ∅
  | 1 => {(0, 0)}
  | n + 2 =>
    let previous := lit (n + 1)
    {p | p ∈ previous ∨ ∃! q, q ∈ previous ∧ knight p q}

theorem main : ∀ (k : ℕ) (x y : ℤ),
    ((x, y) ∈ lit (2 ^ k + 1) ∧ (x, y) ∉ lit (2 ^ k)) ↔
      (y = 2 * x ∨ y = -(2 * x) ∨ x = 2 * y ∨ x = -(2 * y)) ∧
        x ^ 2 + y ^ 2 = 5 * 4 ^ k := by
  sorry

end OMA.S_oeis_a319018
