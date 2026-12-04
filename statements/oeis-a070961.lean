import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# The conjectured upper and lower limits for OEIS A070961

Source: https://oeis.org/A070961, Benoit Cloitre, May 16, 2002.
Credit: @cphysics2001

The entry gives only the first decimal digit of the proposed lower limit, writing
`0,7...`. We express this prefix by the half-open interval `[7/10, 8/10)`
using the usual decimal expansion without an infinite tail of nines.
-/

namespace OMA.S_oeis_a070961

open Filter

/-- Count positive `k ≤ n` with a different number of prime factors, with multiplicity. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun k => k.primeFactorsList.length ≠ n.primeFactorsList.length).card

noncomputable def ratio (n : ℕ) : ℝ := (a n : ℝ) / n

theorem main : limsup ratio atTop = 1 ∧ liminf ratio atTop ∈ Set.Ico (7 / 10 : ℝ) (8 / 10) := by
  sorry

end OMA.S_oeis_a070961
