import OMAStatements.S_mo_92417
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The uniform exponential return-time estimate fails

Source: MathOverflow 92417, posed by sqz in 2012.
https://mathoverflow.net/questions/92417
Proof and formalization: cphysics2001 with Codex, 2026-12-02.

The first-return survival probability at time t is 1 / sqrt(t+1). We construct
a time-homogeneous kernel on the integer lattice realizing this law. At x=n²
and k=n+1, one excursion of length n²-n and n immediate returns give a
Poisson-smoothed contribution bounded below by a constant times p^n/n^5,
where p is the immediate-return probability. This contradicts every proposed
uniform bound C exp(-a n²). The refutation uses the exponential part of the
conjunction; it does not decide the separate comparison for k < x^α.
-/

/-! An explicit recurrent age process on the integer lattice for MathOverflow 92417.
At age n it either returns to zero or advances to age n+1. -/
namespace MO92417Renewal
open OMA.S_mo_92417 Filter
open scoped Topology

noncomputable def survival (n : ℕ) : ℝ := (Real.sqrt (n + 1))⁻¹

theorem survival_pos (n : ℕ) : 0 < survival n := by unfold survival; positivity

theorem survival_anti (n : ℕ) : survival (n+1) ≤ survival n := by
  unfold survival
  apply inv_anti₀ (by positivity)
  apply Real.sqrt_le_sqrt
  push_cast
  linarith

@[simp] theorem survival_zero : survival 0 = 1 := by simp [survival]

def posn (n : ℕ) : Lattice 1 := fun _ => (n : ℤ)

@[simp] theorem posn_zero : posn 0 = 0 := rfl

theorem posn_succ_ne (n : ℕ) : posn (n+1) ≠ 0 := by
  intro h
  have hh := congrFun h (0 : Fin 1)
  simp [posn] at hh
  omega

noncomputable def kernel (z y : Lattice 1) : ℝ :=
  let n := (z 0).toNat
  let q := survival (n+1) / survival n
  (if y = posn (n+1) then q else 0) + (if y = 0 then 1 - q else 0)

theorem kernel_nonneg (z y : Lattice 1) : 0 ≤ kernel z y := by
  have hq := (div_le_one (survival_pos (z 0).toNat)).mpr (survival_anti (z 0).toNat)
  unfold kernel
  dsimp only
  apply add_nonneg
  · split
    · exact (div_pos (survival_pos _) (survival_pos _)).le
    · rfl
  · split
    · exact sub_nonneg.mpr hq
    · rfl

theorem kernel_row (z : Lattice 1) : HasSum (kernel z) 1 := by
  let n := (z 0).toNat
  let q := survival (n+1) / survival n
  have h₁ : HasSum (fun y : Lattice 1 => if y = posn (n+1) then q else 0) q :=
    hasSum_ite_eq _ _
  have h₂ : HasSum (fun y : Lattice 1 => if y = 0 then 1-q else 0) (1-q) :=
    hasSum_ite_eq _ _
  change HasSum (fun y : Lattice 1 => (if y = posn (n+1) then q else 0) +
    (if y = 0 then 1-q else 0)) 1
  simpa only [add_sub_cancel] using h₁.add h₂

theorem alive (n : ℕ) (y : Lattice 1) :
    (if n = 0 ∨ y ≠ 0 then arrival kernel n y else 0) =
      if y = posn n then survival n else 0 := by
  induction n generalizing y with
  | zero => simp [arrival]
  | succ n ih =>
    have hstep : arrival kernel (n+1) y = survival n * kernel (posn n) y := by
      simp only [arrival, ih, ite_mul, zero_mul, tsum_ite_eq]
    have hp := (survival_pos n).ne'
    by_cases hy : y = 0
    · simp [hy, Ne.symm (posn_succ_ne n)]
    · simp [hy, hstep, kernel, posn, hp, mul_ite, mul_div_cancel₀]

theorem first_succ (n : ℕ) :
    firstReturn kernel (n+1) = survival n - survival (n+1) := by
  unfold firstReturn
  simp only [arrival, alive, ite_mul, zero_mul, tsum_ite_eq]
  have h0 := Ne.symm (posn_succ_ne n)
  change survival n * ((if (0 : Lattice 1) = posn ((n : ℤ).toNat + 1) then
      survival ((n : ℤ).toNat + 1) / survival (n : ℤ).toNat else 0) +
      (if (0 : Lattice 1) = 0 then 1 - survival ((n : ℤ).toNat + 1) / survival (n : ℤ).toNat else 0)) = _
  simp only [Int.toNat_natCast, if_neg h0, if_true, zero_add]
  field_simp [(survival_pos n).ne']

/-- The probability of avoiding the origin for `n` steps tends to zero. -/
theorem survival_tends_zero : Tendsto survival atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h)

/-- The first-return law has total mass one, so this walk is recurrent. -/
theorem recurrent : HasSum (firstReturn kernel) 1 := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, show firstReturn kernel 0 = 0 by rfl, sub_zero]
  simp_rw [first_succ]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => sub_nonneg.mpr (survival_anti i)) 1).mpr
  simp_rw [Finset.sum_range_sub']
  simpa only [survival_zero, sub_zero] using survival_tends_zero.const_sub 1

end MO92417Renewal

/-! Estimates for the decrement of an inverse square root in the age-process example. -/
namespace MO92417Tail

noncomputable def decrement (x : ℝ) : ℝ :=
  (Real.sqrt x)⁻¹ - (Real.sqrt (x+1))⁻¹

theorem decrement_bounds {x : ℝ} (hx : 1 ≤ x) :
    (1 : ℝ) / (6 * (x * Real.sqrt x)) ≤ decrement x ∧
      decrement x ≤ 1 / (x * Real.sqrt x) := by
  let A := Real.sqrt x
  let B := Real.sqrt (x+1)
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < x+1 := by linarith
  have ha : 0 < A := Real.sqrt_pos.2 hx₀
  have hb : 0 < B := Real.sqrt_pos.2 hx₁
  have has : A^2 = x := Real.sq_sqrt hx₀.le
  have hbs : B^2 = x+1 := Real.sq_sqrt hx₁.le
  have hab : A ≤ B := Real.sqrt_le_sqrt (by linarith)
  have hba : B ≤ 2*A := by
    by_contra! h
    have hs := mul_self_lt_mul_self (by positivity : 0 ≤ 2*A) h
    nlinarith
  have hfac : (B-A)*(B+A) = 1 := by nlinarith
  have hsum : 0 < B+A := by positivity
  have heq : decrement x = 1 / (A*B*(B+A)) := by
    change A⁻¹ - B⁻¹ = _
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hsum]
    nlinarith
  have low : A*A*A ≤ A*B*(B+A) := by gcongr; linarith
  have high : A*B*(B+A) ≤ 6*(A*A*A) := calc
    _ ≤ A*(2*A)*(2*A+A) := by gcongr
    _ = _ := by ring
  have hcube : A*A*A = x*Real.sqrt x := by change A*A*A = x*A; rw [← has]; ring
  rw [heq, ← hcube]
  constructor
  · exact one_div_le_one_div_of_le (by positivity) high
  · exact one_div_le_one_div_of_le (by positivity) low

theorem power_identity {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 + (1/2 : ℝ))) = 1 / (x * Real.sqrt x) := by
  rw [Real.rpow_neg hx.le, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

theorem tail {x : ℝ} (hx : 1 ≤ x) :
    (1/6 : ℝ) * x ^ (-(1+(1/2 : ℝ))) ≤ decrement x ∧
      decrement x ≤ x ^ (-(1+(1/2 : ℝ))) := by
  rw [power_identity (by linarith : 0 < x)]
  convert decrement_bounds hx using 2; ring

theorem lower_in_square {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n^2) :
    1 / (6*(n : ℝ)^3) ≤ decrement m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hmn' : (m : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hmn
  have hroot : Real.sqrt (m : ℝ) ≤ n := by
    simpa [Real.sqrt_sq (Nat.cast_nonneg n)] using Real.sqrt_le_sqrt hmn'
  apply le_trans _ (decrement_bounds hm').1
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_succ]
  gcongr

end MO92417Tail

/-! Bounds for a convolution mass and its Poisson smoothing in MathOverflow 92417. -/

namespace MO92417Convolution

open OMA.S_mo_92417

theorem convolution_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (k n : ℕ) :
    0 ≤ convolution f k n := by
  induction k generalizing n with
  | zero => simp only [convolution]; split <;> norm_num
  | succ k ih => exact Finset.sum_nonneg fun j _ => mul_nonneg (hf j) (ih _)

theorem convolution_le_one {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hm : HasSum f 1) (k n : ℕ) :
    convolution f k n ≤ 1 := by
  induction k generalizing n with
  | zero => simp only [convolution]; split <;> norm_num
  | succ k ih =>
    calc
      convolution f (k+1) n ≤ ∑ j ∈ Finset.range (n+1), f j :=
        Finset.sum_le_sum fun j _ => by simpa using mul_le_mul_of_nonneg_left (ih (n-j)) (hf j)
      _ ≤ 1 := hm.tsum_eq ▸ hm.summable.sum_le_tsum _ (fun i _ => hf i)

theorem one_path {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (n m : ℕ) :
    f 1 ^ n * f m ≤ convolution f (n+1) (n+m) := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, Nat.zero_add]
    calc
      f m = f m * convolution f 0 (m - m) := by simp [convolution]
      _ ≤ convolution f 1 m := Finset.single_le_sum
        (f := fun j => f j * convolution f 0 (m-j))
        (fun j _ => mul_nonneg (hf j) (convolution_nonneg hf _ _))
        (Finset.mem_range.mpr (Nat.lt_succ_self m))
  | succ n ih =>
    calc
      f 1 ^ (n+1) * f m = f 1 * (f 1 ^ n * f m) := by ring
      _ ≤ f 1 * convolution f (n+1) ((n+1+m)-1) := by
        simpa only [show n+1+m-1 = n+m by omega] using mul_le_mul_of_nonneg_left ih (hf 1)
      _ ≤ convolution f (n+1+1) (n+1+m) := Finset.single_le_sum
        (f := fun j => f j * convolution f (n+1) (n+1+m-j))
        (fun j _ => mul_nonneg (hf j) (convolution_nonneg hf _ _))
        (Finset.mem_range.mpr (by omega))

theorem summable_terms {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (hm : HasSum f 1)
    (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : Summable (fun n : ℕ => if 2*k ≤ n then
      convolution f k n * Real.exp (-x) * x ^ n / n.factorial else 0) := by
  apply Summable.of_nonneg_of_le (f := fun n : ℕ => Real.exp (-x) * (x^n / n.factorial))
  · intro n
    split
    · exact div_nonneg (mul_nonneg (mul_nonneg (convolution_nonneg hf _ _) (Real.exp_pos _).le)
        (pow_nonneg hx _)) (by positivity)
    · exact le_rfl
  · intro n
    split
    · calc
        convolution f k n * Real.exp (-x) * x^n / n.factorial =
            convolution f k n * (Real.exp (-x) * (x^n / n.factorial)) := by ring
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (convolution_le_one hf hm k n)
                      (show 0 ≤ Real.exp (-x) * (x^n / n.factorial) by positivity)
    · positivity
  · exact (Real.summable_pow_div_factorial x).mul_left _

theorem term_le_g {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (hm : HasSum f 1)
    {k N : ℕ} {x : ℝ} (hx : 0 ≤ x) (hN : 2*k ≤ N) :
    convolution f k N * Real.exp (-x) * x ^ N / N.factorial ≤ g f k x := by
  have h := (summable_terms hf hm k hx).le_tsum N (fun n _ => by
    split
    · exact div_nonneg (mul_nonneg (mul_nonneg (convolution_nonneg hf _ _) (Real.exp_pos _).le)
        (pow_nonneg hx _)) (by positivity)
    · exact le_rfl)
  simpa only [if_pos hN, g] using h

end MO92417Convolution

namespace MO92417Decay

open Filter

noncomputable def poissonConstant : ℝ := 2 * Stirling.stirlingSeq 1

theorem poissonConstant_pos : 0 < poissonConstant :=
  mul_pos (by norm_num) (Stirling.stirlingSeq'_pos 0)

/-- A Poisson variable with positive integer mean has at least this much mass
at its mean. The weaker inverse-linear bound suffices for the return estimate. -/
theorem poisson_diagonal_lower (N : ℕ) (hN : 0 < N) :
    1 / (poissonConstant * N) ≤ Real.exp (-(N : ℝ)) * (N : ℝ)^N / N.factorial := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnpos : (0 : ℝ) < N := by positivity
  have hseq : Stirling.stirlingSeq N ≤ Stirling.stirlingSeq 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  have hden : 0 < Real.sqrt (2 * N : ℝ) * ((N : ℝ) / Real.exp 1)^N := by positivity
  have hfac := (div_le_iff₀ hden).mp hseq
  have hsqrt : Real.sqrt (2 * N : ℝ) ≤ 2 * N := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg ((N : ℝ) - 1)]⟩
  have hpow : ((N : ℝ) / Real.exp 1)^N = Real.exp (-(N : ℝ)) * (N : ℝ)^N := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg]
    ring
  have hp : 0 ≤ ((N : ℝ) / Real.exp 1)^N := by positivity
  have hfactor : (N.factorial : ℝ) ≤ poissonConstant * N *
      (Real.exp (-(N : ℝ)) * (N : ℝ)^N) := by
    calc
      _ ≤ Stirling.stirlingSeq 1 * (Real.sqrt (2 * N : ℝ) * ((N : ℝ) / Real.exp 1)^N) := hfac
      _ ≤ Stirling.stirlingSeq 1 * ((2 * N : ℝ) * ((N : ℝ) / Real.exp 1)^N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt hp)
          (Stirling.stirlingSeq'_pos 0).le
      _ = _ := by rw [hpow, poissonConstant]; ring
  have hcpos := mul_pos poissonConstant_pos hnpos
  have hfpos : 0 < (N.factorial : ℝ) := by positivity
  exact (div_le_div_iff₀ hcpos hfpos).mpr (by simpa only [one_mul, mul_one, mul_comm] using hfactor)

theorem poisson_square_lower (n : ℕ) (hn : 0 < n) :
    1 / (poissonConstant * (n : ℝ)^2) ≤
      Real.exp (-((n : ℝ)^2)) * ((n : ℝ)^2)^(n^2) / (n^2).factorial := by
  simpa only [Nat.cast_pow] using poisson_diagonal_lower (n^2) (pow_pos hn 2)

/-- A Gaussian in the integer parameter eventually lies below any positive
geometric sequence multiplied by a fixed inverse power. -/
theorem eventually_gaussian_lt_geometric_div_rpow {a C p c b : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hp : 0 < p) (hc : 0 < c) (hb : 0 ≤ b) :
    ∀ᶠ n : ℕ in atTop, C * Real.exp (-a * (n : ℝ)^2) < c * p^n / (n : ℝ)^b := by
  let B := |Real.log C - Real.log c| + |Real.log p| + b
  have hcut : ∀ᶠ n : ℕ in atTop, B / a < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (B / a))
  filter_upwards [hcut, eventually_ge_atTop 1] with n hlarge hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  have hquad := mul_lt_mul_of_pos_right ((div_lt_iff₀ ha).mp hlarge) hnpos
  have hconst : Real.log C - Real.log c ≤ |Real.log C - Real.log c| * n := by
    have hdiff := mul_le_mul_of_nonneg_left hn1 (abs_nonneg (Real.log C - Real.log c))
    rw [mul_one] at hdiff
    exact (le_abs_self _).trans hdiff
  have hgeom := mul_le_mul_of_nonneg_right (neg_le_abs (Real.log p)) hnpos.le
  have hpoly := mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos hnpos).trans (by linarith : (n : ℝ) - 1 ≤ n)) hb
  have he : Real.log C + (-a * (n : ℝ)^2) <
      (Real.log c + (n : ℝ) * Real.log p) - Real.log (n : ℝ) * b := by
    dsimp [B] at hquad
    nlinarith only [hquad, hconst, hgeom, hpoly]
  have h := Real.exp_lt_exp.mpr he
  rw [Real.exp_add, Real.exp_log hC, Real.exp_sub, Real.exp_add, Real.exp_log hc,
    Real.exp_nat_mul, Real.exp_log hp, ← Real.rpow_def_of_pos hnpos] at h
  exact h

/-- The two polynomial factors here are the long return and the Poisson mass
at the square time, respectively. -/
theorem eventually_gaussian_lt_path_lower {a C p : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, C * Real.exp (-a * (n : ℝ)^2) <
      (p^n * (1 / (6 * (n : ℝ)^3))) * (1 / (poissonConstant * (n : ℝ)^2)) := by
  have hc : 0 < 1 / (6 * poissonConstant) :=
    one_div_pos.mpr (mul_pos (by norm_num) poissonConstant_pos)
  have h := eventually_gaussian_lt_geometric_div_rpow
    (b := ((5 : ℕ) : ℝ)) ha hC hp hc (by norm_num)
  simp only [Real.rpow_natCast] at h
  filter_upwards [h, eventually_gt_atTop 0] with n hh hn
  refine hh.trans_eq ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp [poissonConstant_pos.ne', hn'.ne']

end MO92417Decay

/-! A counterexample to the uniform exponential estimate in MathOverflow 92417.
The example is a recurrent one-dimensional, site-dependent Markov walk.
At x = n² and k = n+1, n immediate returns and one long excursion
already contribute more than any proposed C exp(-a x). -/

namespace MO92417Counterexample
open OMA.S_mo_92417 MO92417Renewal MO92417Tail Filter

noncomputable abbrev returnMass : ℕ → ℝ := firstReturn kernel

theorem first_eq {m : ℕ} (hm : 0 < m) : returnMass m = decrement m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  change firstReturn kernel (j+1) = _
  rw [first_succ]
  simp [survival, decrement, Nat.cast_add, Nat.cast_one]

theorem first_nonneg (m : ℕ) : 0 ≤ returnMass m := by
  cases m with
  | zero => rfl
  | succ n =>
    change 0 ≤ firstReturn kernel (n+1)
    rw [first_succ]
    exact sub_nonneg.mpr (survival_anti n)

theorem first_tail : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
    c * (n : ℝ) ^ (-(1 + (1/2 : ℝ))) ≤ returnMass n ∧
      returnMass n ≤ C * (n : ℝ) ^ (-(1 + (1/2 : ℝ))) := by
  refine ⟨1/6, 1, by norm_num, by norm_num, 1, ?_⟩
  intro n hn
  rw [first_eq (by omega : 0 < n), one_mul]
  exact tail (by exact_mod_cast hn)

theorem first_one_pos : 0 < returnMass 1 := by
  have h := lower_in_square (n := 1) (m := 1) (by decide) (by decide) (by decide)
  rw [first_eq (by decide : 0 < 1)]
  exact lt_of_lt_of_le (by norm_num) h

open MO92417Decay MO92417Convolution

theorem polynomial_lower (n : ℕ) (hn : 3 ≤ n) :
    (returnMass 1 ^ n * (1 / (6*(n:ℝ)^3))) * (1 / (poissonConstant*(n:ℝ)^2)) ≤
      g returnMass (n+1) ((n:ℝ)^2) := by
  let m := n^2 - n
  have hsq := Nat.mul_le_mul_right n hn
  have hnn : n ≤ n^2 := by nlinarith
  have hsum : n + m = n^2 := by dsimp [m]; omega
  have hm : 0 < m := Nat.sub_pos_of_lt (by nlinarith : n < n^2)
  have hcut : 2*(n+1) ≤ n^2 := by nlinarith
  have hlow := lower_in_square (n := n) (m := m) (by omega) hm (Nat.sub_le _ _)
  rw [← first_eq hm] at hlow
  have hpath := one_path first_nonneg n m
  rw [hsum] at hpath
  have hpoisson := poisson_square_lower n (by omega)
  have hsingle := term_le_g first_nonneg recurrent (k := n+1) (N := n^2)
    (x := (n:ℝ)^2) (by positivity) hcut
  have hp : 0 ≤ returnMass 1 := first_one_pos.le
  have hfm := first_nonneg m
  calc
    _ ≤ (returnMass 1 ^ n * returnMass m) * (Real.exp (-((n:ℝ)^2)) * ((n:ℝ)^2)^(n^2) / (n^2).factorial) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlow (pow_nonneg hp _)) hpoisson
        (one_div_nonneg.mpr (mul_nonneg poissonConstant_pos.le (sq_nonneg _)))
        (mul_nonneg (pow_nonneg hp _) hfm)
    _ ≤ convolution returnMass (n+1) (n^2) * (Real.exp (-((n:ℝ)^2)) * ((n:ℝ)^2)^(n^2) / (n^2).factorial) := by
      exact mul_le_mul_of_nonneg_right hpath (by positivity)
    _ ≤ _ := by convert hsingle using 1; ring

end MO92417Counterexample

open OMA.S_mo_92417 MO92417Counterexample MO92417Renewal MO92417Decay Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92417.main) := by
  intro proposed
  obtain ⟨a,C,ha,hC,X,_,bound⟩ :=
    (proposed 1 (by decide) kernel kernel_nonneg kernel_row (1/2) (by norm_num) (by norm_num)
      recurrent first_tail).2
  have hstrict := eventually_gaussian_lt_path_lower ha hC first_one_pos
  have hx : ∀ᶠ n : ℕ in atTop, X ≤ (n:ℝ)^2 :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop X
  obtain ⟨n,hn,hs,hx'⟩ := ((eventually_ge_atTop (3:ℕ)).and (hstrict.and hx)).exists
  have hr : ((n:ℝ)^2)^(1/2:ℝ) < (n+1:ℕ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg n)]
    exact_mod_cast Nat.lt_succ_self n
  have hu := bound _ hx' (n+1) (by omega) hr
  have hl := polynomial_lower n hn
  exact (not_lt_of_ge (le_trans hl hu)) hs
