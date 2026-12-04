import OMAStatements.S_oeis_a226617
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A constructive proof for OEIS A226617 (Geoffrey H. Morley), by @cphysics2001
with Codex. We adapt our earlier integer-orbit proof to @ssepic's natural-number
statement. @etaubman independently gave the same Euler-theorem construction.
-/
open OMA.S_oeis_a226617

namespace A226617Proof

/-- Euler's theorem supplies t such that 1 + t(3^n − 2^n) is a power of two. -/
private theorem parameters (n : ℕ) (hn : 0 < n) :
    ∃ E : ℕ, ∃ t : ℤ, 0 < E ∧ 0 < t ∧
      (2 : ℤ)^E = 1 + t * (3^n - 2^n) := by
  let D : ℕ := 3^n - 2^n
  have hlt : (2:ℕ)^n < 3^n := Nat.pow_lt_pow_left (by decide) (by omega)
  have hd : 0 < D := Nat.sub_pos_of_lt hlt
  have hodd : Odd D := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h3 : Odd ((3:ℕ)^(j+1)) := (by decide : Odd (3:ℕ)).pow
    obtain ⟨w, hw⟩ := h3
    refine ⟨D / 2, ?_⟩
    dsimp [D]
    rw [pow_succ (2:ℕ)]
    rw [pow_succ (2:ℕ)] at hlt
    omega
  let E := D.totient
  have he : 0 < E := Nat.totient_pos.mpr hd
  have hmod := (Nat.ModEq.pow_totient hodd.coprime_two_left).symm
  obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp hmod
  have heq : (2:ℤ)^E = 1 + t * (3^n - 2^n) := by
    dsimp [D] at ht
    push_cast [Int.ofNat_sub (Nat.le_of_lt hlt)] at ht
    dsimp [E, D]
    linarith only [ht, mul_comm t ((3:ℤ)^n-2^n)]
  have h1 : 1 < (2:ℤ)^E := one_lt_pow₀ (by decide) (by omega)
  have h2 : (2:ℤ)^n < 3^n := by exact_mod_cast hlt
  refine ⟨E, t, he, ?_, heq⟩
  by_contra! h
  linarith [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr h2.le)]

private def step (k x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + k) / 2

/-- The constructed orbit has n odd states, then E divisions by two, with no earlier return. -/
private theorem integerOrbit (n : ℕ) (hn : 0 < n) :
    ∃ k : ℤ, 0 < k ∧ Odd k ∧ ∃ L : ℕ, 0 < L ∧ (step k)^[L] 1 = 1 ∧
      (∀ i, 0 < i → i < L → (step k)^[i] 1 ≠ 1) ∧
      ((Finset.range L).filter (fun i => (step k)^[i] 1 % 2 = 1)).card = n := by
  obtain ⟨E,t,hE,ht,heq⟩ := A226617Proof.parameters n hn
  let k : ℤ := 2^n * t - 1
  let x (i : ℕ) : ℤ := 1 + t * (3^i * 2^(n-i) - 2^n)
  have hsplit (i : ℕ) (hi : i < n) :
      (2:ℤ)^(n-i) = 2^(n-(i+1)) * 2 := by
    rw [← pow_succ]; congr 1; omega
  have hstep (i : ℕ) (hi : i < n) : 2 * x (i+1) = 3 * x i + k := by
    dsimp [x,k]
    rw [hsplit i hi, pow_succ (3:ℤ)]
    ring
  have hinc (i : ℕ) (hi : i < n) : x i < x (i+1) := by
    dsimp [x]
    rw [hsplit i hi, pow_succ (3:ℤ)]
    nlinarith [show 0 < t * (3:ℤ)^i * 2^(n-(i+1)) by positivity]
  have hx0 : x 0 = 1 := by simp [x]
  have hxn : x n = 2^E := by simpa [x] using heq.symm
  have htwo : (2:ℤ)^n = 2^(n-1)*2 := by simpa using hsplit 0 hn
  have hodd (i : ℕ) (hi : i < n) : x i % 2 = 1 := by
    dsimp [x]
    rw [hsplit i hi, htwo]
    simp [Int.add_emod, Int.sub_emod, Int.mul_emod]
  have hit (i : ℕ) (hi : i ≤ n) : (step k)^[i] 1 = x i := by
    induction i with
    | zero => simpa using hx0.symm
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp only [step, hodd i (by omega), if_false, Int.reduceEq]
      have := hstep i (by omega)
      omega
  have htail (j : ℕ) (hj : j ≤ E) : (step k)^[n+j] 1 = 2^(E-j) := by
    induction j with
    | zero => simpa [hit n le_rfl] using hxn
    | succ j ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (by omega)]
      have hh : (2:ℤ)^(E-j) = 2^(E-(j+1))*2 := by
        rw [← pow_succ]; congr 1; omega
      simp [step, hh]
  have hfirst (i : ℕ) (hi : i ≤ n) (hpos : 0 < i) : 1 < x i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have h := hinc i (by omega)
      by_cases hz : i = 0
      · simpa [hz, hx0] using h
      · exact lt_trans (ih (by omega) (by omega)) h
  have hafter (i : ℕ) (hni : n ≤ i) (hi : i < n + E) :
      1 < (step k)^[i] 1 ∧ (step k)^[i] 1 % 2 = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hni
    rw [htail j (by omega)]
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : E-j ≠ 0)
    rw [hr, pow_succ]
    constructor
    · have : 0 < (2:ℤ)^r := by positivity
      omega
    · simp
  have hkodd : Odd k := by
    refine ⟨2^(n-1)*t - 1, ?_⟩
    dsimp [k]; rw [htwo]; ring
  have hk : 0 < k := by
    have : 0 < (2:ℤ)^(n-1)*t := by positivity
    dsimp [k]; rw [htwo]; linarith
  refine ⟨k,hk,hkodd,n+E, by omega, ?_, ?_, ?_⟩
  · simpa using htail E le_rfl
  · intro i hpos hi
    by_cases h : i < n
    · rw [hit i h.le]; exact (hfirst i h.le hpos).ne'
    · exact (hafter i (by omega) hi).1.ne'
  · suffices h : ((Finset.range (n+E)).filter (fun i => (step k)^[i] 1 % 2 = 1)) =
        Finset.range n by rw [h, Finset.card_range]
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi,hodd'⟩
      by_contra! h
      have := (hafter i h hi).2
      omega
    · intro h
      exact ⟨by omega, by rw [hit i h.le]; exact hodd i h⟩

private theorem cast_step (k x : ℕ) : (T k x : ℤ) = step k x := by
  unfold T step
  by_cases h : x % 2 = 0
  · have hz : (x : ℤ) % 2 = 0 := by exact_mod_cast h
    simp [h, hz, Int.natCast_ediv]
  · have hz : (x : ℤ) % 2 ≠ 0 := by exact_mod_cast h
    simp [h, hz, Int.natCast_ediv]

private theorem cast_orbit (k i : ℕ) : (((T k)^[i] 1 : ℕ) : ℤ) = (step k)^[i] 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', cast_step, ih]

end A226617Proof

open A226617Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a226617.main := by
  intro n hn
  obtain ⟨k, hk, hkodd, L, hL, hret, hfirst, hcount⟩ := integerOrbit n hn
  lift k to ℕ using hk.le
  have periodic : Function.IsPeriodicPt (T k) L 1 := by
    change (T k)^[L] 1 = 1
    exact_mod_cast (cast_orbit k L).trans hret
  have pos := periodic.minimalPeriod_pos hL
  have period : Function.minimalPeriod (T k) 1 = L := by
    apply le_antisymm (periodic.minimalPeriod_le hL)
    by_contra! h
    apply hfirst _ pos h
    rw [← cast_orbit]
    have hfix : (T k)^[Function.minimalPeriod (T k) 1] 1 = 1 :=
      Function.isPeriodicPt_minimalPeriod _ _
    simp [hfix]
  refine ⟨k, ?_, pos, ?_⟩
  · exact_mod_cast hkodd
  · rw [period, ← hcount]
    congr 1
    apply Finset.filter_congr
    intro i _
    rw [← cast_orbit, Nat.odd_iff]
    constructor <;> intro h <;> exact_mod_cast h
