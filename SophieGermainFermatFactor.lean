import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.GCDMonoid.Finset

/-! A Fermat congruence at a product restricts the order at each prime factor. -/

namespace SophieGermainFermatFactor

/-- If the Fermat congruence holds at `n = P * a`, the order at `P`
divides both `P - 1` and `a - 1`. The cofactor may equal one. -/
theorem order_dvd_gcd {n P a b : ℕ} (hP : P.Prime) (ha : 1 ≤ a)
    (hn : n = P * a) (hF : b ^ (n - 1) ≡ 1 [MOD n]) :
    orderOf (b : ZMod P) ∣ Nat.gcd (P - 1) (a - 1) := by
  subst n
  letI : Fact P.Prime := ⟨hP⟩
  have hPa : P ≤ P * a := Nat.le_mul_of_pos_right P ha
  have hexp : P * a - 1 ≠ 0 := by have := hP.two_le; omega
  have hpow : (b : ZMod P) ^ (P * a - 1) = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ P).2 (hF.of_dvd (dvd_mul_right P a))
  have hb : (b : ZMod P) ≠ 0 := by
    intro hz
    simp [hz, zero_pow hexp] at hpow
  have hdP := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb)
  have hdn := orderOf_dvd_of_pow_eq_one hpow
  have hsplit : P * a - 1 = (P - 1) * a + (a - 1) := by
    rw [Nat.sub_mul, Nat.one_mul]
    have := Nat.le_mul_of_pos_left a hP.pos
    omega
  rw [hsplit] at hdn
  exact Nat.dvd_gcd hdP ((Nat.dvd_add_right (dvd_mul_of_dvd_left hdP a)).mp hdn)

/-- An order larger than the positive cofactor minus one rules out a Fermat pass. -/
theorem fails_of_large_order {n P a b : ℕ} (hP : P.Prime) (ha : 1 < a)
    (hn : n = P * a) (horder : a - 1 < orderOf (b : ZMod P)) :
    ¬ b ^ (n - 1) ≡ 1 [MOD n] := by
  intro hF
  have hd := (order_dvd_gcd hP ha.le hn hF).trans (Nat.gcd_dvd_right _ _)
  exact (Nat.not_le_of_lt horder) (Nat.le_of_dvd (by omega) hd)

/-- When all bases in a finite set pass, the lcm of all their orders
at the prime factor obeys the same divisor bound. -/
theorem lcm_orders_dvd_gcd {n P a : ℕ} (bases : Finset ℕ) (hP : P.Prime)
    (ha : 1 ≤ a) (hn : n = P * a)
    (hF : ∀ b ∈ bases, b ^ (n - 1) ≡ 1 [MOD n]) :
    bases.lcm (fun b => orderOf (b : ZMod P)) ∣ Nat.gcd (P - 1) (a - 1) := by
  exact Finset.lcm_dvd fun b hb => order_dvd_gcd hP ha hn (hF b hb)

end SophieGermainFermatFactor
