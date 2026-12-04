import Mathlib.Data.Nat.Digits.Defs

/-!
# The last new terms in OEIS A389364

Source: https://oeis.org/A389364 (Karl-Heinz Hofmann, OEIS Foundation, CC BY-SA 4.0).
Credit: @cphysics2001

A new term cannot be obtained from an earlier term by appending one or more
zeros. The conjecture names the two largest such terms, in increasing order.
-/

namespace OMA.S_oeis_a389364

def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-- A two-digit Harshad stopping value with digit sum ten. -/
def Terminal (r : ℕ) : Prop :=
  10 ≤ r ∧ r < 100 ∧ digitSum r = 10 ∧ ¬ 10 ∣ r

/-- Exactly `k` successful digit-sum divisions lead from `n` to a terminal. -/
inductive Chain : ℕ → ℕ → Prop where
  | stop {r} (hr : Terminal r) : Chain 0 r
  | step {k x y} (tail : Chain k y) (hd : 1 < digitSum x)
      (hxy : x = digitSum x * y) : Chain (k + 1) x

/-- Positive-length chains start at a Harshad number, as required by A389364. -/
def Member (n : ℕ) : Prop :=
  ∃ k, 0 < k ∧ Chain k n ∧ (Nat.digits 10 n).length = k + 2

def NewTerm (n : ℕ) : Prop :=
  Member n ∧ ¬ ∃ m e : ℕ, m < n ∧ Member m ∧ 0 < e ∧ n = 10 ^ e * m

theorem main : ∀ n : ℕ, 9723402 ≤ n →
    (NewTerm n ↔ n = 9723402 ∨ n = 74401740) := by
  sorry

end OMA.S_oeis_a389364
