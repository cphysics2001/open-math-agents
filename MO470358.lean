import OMAStatements.S_mo_470358

/-!
# Vanishing progressions for the shifted two-squares correlation

For https://mathoverflow.net/questions/470358. Every term vanishes when the
modulus is a multiple of four and the residue is two or three modulo four.
-/

namespace OMA.S_mo_470358

private theorem square_mod_four (z : ℤ) : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
  rw [pow_two, Int.mul_emod]
  have hr : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> rw [h] <;> decide

theorem representations_eq_zero_of_mod_four {n : ℕ} (hn : n % 4 = 3) :
    representations n = 0 := by
  haveI : IsEmpty {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)} := ⟨by
    rintro ⟨⟨x, y⟩, hxy⟩
    change x ^ 2 + y ^ 2 = (n : ℤ) at hxy
    have hn' : (n : ℤ) % 4 = 3 := by exact_mod_cast hn
    have hm := congrArg (fun z : ℤ => z % 4) hxy
    change (x ^ 2 + y ^ 2) % 4 = (n : ℤ) % 4 at hm
    rw [Int.add_emod, hn'] at hm
    rcases square_mod_four x with hx | hx <;> rcases square_mod_four y with hy | hy <;>
      rw [hx, hy] at hm <;> norm_num at hm⟩
  exact Nat.card_of_isEmpty

theorem correlation_eq_zero_of_mod_four {q a : ℕ} (hq : 4 ∣ q)
    (ha : a % 4 = 2 ∨ a % 4 = 3) (X : ℕ) : correlation q a X = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  have hclass := (Finset.mem_filter.mp hn).2
  have heq : n % 4 = a % 4 := by rw [← Nat.mod_mod_of_dvd n hq, hclass]
  rcases ha with ha | ha
  · have hs : (n + 1) % 4 = 3 := by omega
    simp [representations_eq_zero_of_mod_four hs]
  · simp [representations_eq_zero_of_mod_four (heq.trans ha)]

open Filter Topology in
theorem zero_density_of_mod_four {q a : ℕ} (hq : 4 ∣ q) (ha : a % 4 = 2 ∨ a % 4 = 3) :
    Tendsto (fun X : ℕ => (correlation q a X : ℝ) / (X : ℝ)) atTop (𝓝 0) := by
  simpa only [correlation_eq_zero_of_mod_four hq ha, Nat.cast_zero, zero_div] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

end OMA.S_mo_470358
