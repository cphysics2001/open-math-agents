import Mathlib.Data.Nat.Digits.Defs

/-! OEIS A389364. The conjecture and its proved closure property are separate below.
The decimal digit lists are least-significant first. -/
namespace A389364

def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-- A two-digit stopping value with digit sum ten. -/
def Terminal (r : ℕ) : Prop :=
  10 ≤ r ∧ r < 100 ∧ digitSum r = 10 ∧ ¬ 10 ∣ r

/-- Exactly k legal divisions lead to a terminal value. -/
inductive Chain : ℕ → ℕ → Prop where
  | stop {r} (hr : Terminal r) : Chain 0 r
  | step {k x y} (tail : Chain k y) (hd : 1 < digitSum x)
      (hxy : x = digitSum x * y) : Chain (k + 1) x

def Member (n : ℕ) : Prop :=
  ∃ k, 0 < k ∧ Chain k n ∧ (Nat.digits 10 n).length = k + 2

/-- OEIS conjectures that beyond the given bound every member is a decimal
shift of an earlier member. The theorem below proves the forward construction. -/
def TailConjecture : Prop :=
  ∀ n, 74401740 < n → Member n → ∃ m, Member m ∧ n = 10 * m

private theorem positive {k n} (h : Chain k n) : 0 < n := by
  induction h with
  | stop hr => exact Nat.lt_of_lt_of_le (by decide : 0 < 10) hr.1
  | step _ hd hxy ih =>
    exact hxy ▸ Nat.mul_pos (by omega) ih

private theorem digitSum_shift {n} (h : 0 < n) : digitSum (10 * n) = digitSum n := by
  simp [digitSum, Nat.digits_base_mul (by decide : 1 < 10) h]

theorem chain_shift {k n} (h : Chain k n) : Chain (k + 1) (10 * n) := by
  induction h with
  | stop hr =>
    have hp := positive (Chain.stop hr)
    have hd := (digitSum_shift hp).trans hr.2.2.1
    exact Chain.step (Chain.stop hr) (by omega) (by rw [hd])
  | @step k x y tail hd hxy ih =>
    have hs := digitSum_shift (positive (Chain.step tail hd hxy))
    apply Chain.step ih (by omega)
    rw [hs]
    calc
      10 * x = 10 * (digitSum x * y) := congrArg (10 * ·) hxy
      _ = digitSum x * (10 * y) := by ac_rfl

theorem member_shift {n} (h : Member n) : Member (10 * n) := by
  obtain ⟨k, hk, hc, hl⟩ := h
  refine ⟨k + 1, by omega, chain_shift hc, ?_⟩
  simp [Nat.digits_base_mul (by decide : 1 < 10) (positive hc), hl]

theorem member_shift_pow {n} (h : Member n) (j : ℕ) : Member (10 ^ j * n) := by
  induction j with
  | zero => simpa using h
  | succ j ih => simpa [pow_succ', Nat.mul_assoc] using member_shift ih

/-- In particular, the conjectured last new term starts an infinite family. -/
theorem last_seed : Member 74401740 := by
  refine ⟨6, by decide, ?_, by decide⟩
  apply Chain.step (y := 2755620) _ (by decide) (by decide)
  apply Chain.step (y := 102060) _ (by decide) (by decide)
  apply Chain.step (y := 11340) _ (by decide) (by decide)
  apply Chain.step (y := 1260) _ (by decide) (by decide)
  apply Chain.step (y := 140) _ (by decide) (by decide)
  apply Chain.step (y := 28) _ (by decide) (by decide)
  exact Chain.stop (by unfold Terminal; decide)

/-- Exhaustive finite search. A member with at most B digits has at most B-2
steps. Each predecessor of y is y*d, where d must be its digit sum, hence
2 ≤ d ≤ 9*B. Each candidate has a unique next value. Return the number of
members, the number that are not shifts of earlier members, and the largest
such member (zero if the range is empty). -/
def searchSummary (places : ℕ) : ℕ × ℕ × ℕ := Id.run do
  let bound := 10 ^ places - 1
  let mut layer : Array ℕ := #[19, 28, 37, 46, 55, 64, 73, 82, 91]
  let mut members : Std.HashSet ℕ := {}
  for depth in [1 : places - 1] do
    let mut predecessors := #[]
    for y in layer do
      for d in [2 : min (9 * places) (bound / y) + 1] do
        let x := y * d
        if digitSum x == d then
          predecessors := predecessors.push x
          if (Nat.digits 10 x).length == depth + 2 then
            members := members.insert x
    layer := predecessors
  let mut count := 0
  let mut largest := 0
  for x in members do
    if x % 10 != 0 || !members.contains (x / 10) then
      count := count + 1
      largest := max largest x
  return (members.size, count, largest)

end A389364
