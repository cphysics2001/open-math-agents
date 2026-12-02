import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Weighted sieve bounds for Sophie Germain companions
The main counts are in namespace SophieGermain. SGFactorSupport and SGFactorBands
bound the actual semiprime contribution by factors and by factor intervals. The two asymptotic
deductions take explicit analytic hypotheses. AnalyticTarget states precisely
what an unconditional end-to-end proof must establish. finite_example is an
unconditional check of both inequalities on a specified interval.

The normalization and sieve inputs follow sections 512 and 516 of the accompanying
research log. Compile in this directory with `lake env lean SophieGermainBounds.lean`.
-/

/-! Exact factor-size tests for the Chen weights at 19/200 and 5/16.
    All endpoints use integer powers. Each conclusion concerns a single
    factorization, so the lemmas apply to any set of eligible prime inputs. -/
namespace SieveWeights

set_option exponentiation.threshold 512

def rough (x r : Nat) : Prop := x ^ 19 ≤ r ^ 200

def belowMarkEnd (x r : Nat) : Prop := r ^ 16 < x ^ 5

instance (x r : Nat) : Decidable (belowMarkEnd x r) := inferInstanceAs (Decidable (r ^ 16 < x ^ 5))

private theorem productPower (a b n : Nat) : (a*b)^n = a^n*b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.pow_succ, ih]
    ac_rfl

/-- If the first four ordered factors fit below x and the least is rough,
    their first two both lie below the marked endpoint. -/
theorem first_two_marked_of_four {x r s t u : Nat} (hx : 1 < x)
    (hrs : r ≤ s) (hst : s ≤ t) (htu : t ≤ u)
    (hsize : r*s*t*u ≤ x) (hr : rough x r) :
    belowMarkEnd x r ∧ belowMarkEnd x s := by
  have hs : s^16 < x^5 := by
    by_cases hsmall : s^16 < x^5
    · exact hsmall
    exfalso
    have h : x^5 ≤ s^16 := by omega
    have hR : x^38 ≤ r^400 := by
      have hh := Nat.pow_le_pow_left (show x^19 ≤ r^200 from hr) 2
      simpa only [← Nat.pow_mul] using hh
    have hS : x^125 ≤ s^400 := by
      have hh := Nat.pow_le_pow_left h 25
      simpa only [← Nat.pow_mul] using hh
    have hT := Nat.le_trans hS (Nat.pow_le_pow_left hst 400)
    have hU := Nat.le_trans hT (Nat.pow_le_pow_left htu 400)
    have large := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hR hS) hT) hU
    have upper := Nat.pow_le_pow_left hsize 400
    simp only [productPower] at upper
    have impossible : x^413 ≤ x^400 := by
      have bound := Nat.le_trans large upper
      simpa only [← Nat.pow_add] using bound
    exact Nat.not_le_of_gt (Nat.pow_lt_pow_right hx (show 400 < 413 by decide)) impossible
  exact ⟨Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hrs 16) hs, hs⟩

/-- On a rough, squarefree factorization, this counts the marked prime divisors. -/
def markCount (x : Nat) : List Nat → Nat
  | [] => 0
  | r :: rest => (if belowMarkEnd x r then 1 else 0) + markCount x rest

theorem four_factor_mark_count {x r s t u : Nat} (rest : List Nat) (hx : 1 < x)
    (hrs : r ≤ s) (hst : s ≤ t) (htu : t ≤ u) (hsize : r*s*t*u ≤ x)
    (hr : rough x r) : 2 ≤ markCount x (r :: s :: t :: u :: rest) := by
  have ⟨h1,h2⟩ := first_two_marked_of_four hx hrs hst htu hsize hr
  change 2 ≤ (if belowMarkEnd x r then 1 else 0) +
    ((if belowMarkEnd x s then 1 else 0) + markCount x (t :: u :: rest))
  simp only [if_pos h1, if_pos h2]
  omega

/-- In the dyad x/2 ≤ D = r*s, the larger semiprime factor is unmarked. -/
theorem semiprime_larger_unmarked {x r s : Nat} (hrs : r ≤ s)
    (hD : 4 ≤ r*s) (hsize : x ≤ 2*(r*s)) : ¬ belowMarkEnd x s := by
  let d := r*s
  have cube : 32 ≤ d^3 :=
    Nat.le_trans (show 32 ≤ 4^3 by decide) (Nat.pow_le_pow_left hD 3)
  have comparison : x^5 ≤ d^8 := calc
    x^5 ≤ (2*d)^5 := Nat.pow_le_pow_left hsize 5
    _ = 32*d^5 := productPower 2 d 5
    _ ≤ d^3*d^5 := Nat.mul_le_mul_right _ cube
    _ = d^8 := (Nat.pow_add d 3 5).symm
  have bound : d ≤ s^2 := by
    simpa only [d, Nat.pow_two] using Nat.mul_le_mul_right s hrs
  have higher := Nat.pow_le_pow_left bound 8
  have hs : x^5 ≤ s^16 := Nat.le_trans comparison (by
    simpa only [← Nat.pow_mul] using higher)
  exact Nat.not_lt_of_ge hs

/-- Twice the row weight before the triple correction, as a signed integer. -/
def twiceRaw (marks : Nat) : Int := 2 - (marks : Int)

/-- Two units for an unmarked triple, one for a singly marked triple. -/
def twiceTriplePenalty (factors marks : Nat) : Int :=
  if factors = 3 then (2 - marks : Nat) else 0

/-- Retain the raw weight on prime and semiprime rows only. -/
def twiceRetained (factors marks : Nat) : Int :=
  if factors ≤ 2 then twiceRaw marks else 0

theorem pointwise_minorant (factors marks : Nat)
    (four : 4 ≤ factors → 2 ≤ marks) :
    twiceRaw marks - twiceTriplePenalty factors marks ≤ twiceRetained factors marks := by
  simp only [twiceRetained, twiceTriplePenalty, twiceRaw]
  by_cases h : factors = 3
  · subst factors
    cases marks with
    | zero => decide
    | succ marks =>
      cases marks with
      | zero => decide
      | succ marks => simp; omega
  · simp only [if_neg h, Int.sub_zero]
    split
    · exact Int.le_refl _
    · rename_i hMany
      have := four (by omega)
      omega

end SieveWeights

/-!
The weighted semiprime estimate has coefficient
`2 * (log (181/19) + log (11/5))`. These lemmas bound that real
number using only an exact rational Taylor polynomial for the exponential.
The asymptotic estimate for the count is a separate analytic assertion.
-/

namespace SophieGermain

open MeasureTheory

/-- A finite upper sieve for a set of candidate inputs. Take `rows`
to be the integers in the progression whose companion is a semiprime
with its smaller factor above the chosen cutoff. The rows themselves
need not be prime. The only size restriction is that every modulus
in `divs` is smaller than every row. -/
theorem switched_finite_majorant (rows divs : Finset ℕ) (weight : ℕ → ℝ)
    (hone : 1 ∈ divs) (hweight : weight 1 = 1)
    (hsmall : ∀ n ∈ rows, ∀ d ∈ divs, d < n) :
    (∑ n ∈ rows, if n.Prime then (1 : ℝ) else 0) ≤
      ∑ n ∈ rows, (∑ d ∈ divs, if d ∣ n then weight d else 0) ^ 2 := by
  apply Finset.sum_le_sum
  intro n hn
  by_cases hp : n.Prime
  · have hdiv (d : ℕ) (hd : d ∈ divs) :
        (if d ∣ n then weight d else 0) = (if d = 1 then weight 1 else 0) := by
      by_cases h : d ∣ n
      · have heq := ((Nat.dvd_prime hp).1 h).resolve_right (hsmall n hn d hd).ne
        simp [heq]
      · have hne : d ≠ 1 := by
          intro heq
          apply h
          simp [heq]
        simp [h, hne]
    rw [Finset.sum_congr rfl hdiv]
    simp [hone, hweight, hp]
  · simpa only [if_neg hp] using
      sq_nonneg (∑ d ∈ divs, if d ∣ n then weight d else 0)

/-- The upper majorant involves only counts of divisibility by pairs
of moduli. These are the finite counts estimated by prime-product
distribution theorems in an asymptotic application. -/
theorem switched_majorant_expand (rows divs : Finset ℕ) (weight : ℕ → ℝ) :
    (∑ n ∈ rows, (∑ d ∈ divs, if d ∣ n then weight d else 0) ^ 2) =
      ∑ d ∈ divs, ∑ e ∈ divs, (weight d * weight e) *
        ∑ n ∈ rows, if d ∣ n ∧ e ∣ n then (1 : ℝ) else 0 := by
  calc
    _ = ∑ n ∈ rows, ∑ d ∈ divs, ∑ e ∈ divs, (weight d * weight e) *
          (if d ∣ n ∧ e ∣ n then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [hd, he]
    _ = _ := by
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.mul_sum]

/-- Separating a proposed main term from its actual absolute progression
error is a finite inequality. No equidistribution is assumed here.
For sieve use, take `model d e` proportional to `1 / φ(lcm d e)`
on the permitted divisors. -/
theorem switched_finite_with_errors (rows divs : Finset ℕ)
    (weight : ℕ → ℝ) (model : ℕ → ℕ → ℝ)
    (hone : 1 ∈ divs) (hweight : weight 1 = 1)
    (hsmall : ∀ n ∈ rows, ∀ d ∈ divs, d < n) :
    (∑ n ∈ rows, if n.Prime then (1 : ℝ) else 0) ≤
      ∑ d ∈ divs, ∑ e ∈ divs,
        ((weight d * weight e) * model d e +
          |weight d * weight e| *
            |(∑ n ∈ rows, if d ∣ n ∧ e ∣ n then (1 : ℝ) else 0) - model d e|) := by
  refine (switched_finite_majorant rows divs weight hone hweight hsmall).trans ?_
  rw [switched_majorant_expand]
  apply Finset.sum_le_sum
  intro d _
  apply Finset.sum_le_sum
  intro e _
  let observed := ∑ n ∈ rows, if d ∣ n ∧ e ∣ n then (1 : ℝ) else 0
  have h := le_abs_self ((weight d * weight e) * (observed - model d e))
  rw [abs_mul, mul_sub] at h
  change (weight d * weight e) * observed ≤ _
  linarith only [h]

/-- Integrated smaller-factor density used in each of the two sieve tails. -/
theorem integral_factor_tail {c : ℝ} (hc : 0 < c) (hhalf : c ≤ 1 / 2) :
    (∫ t in c..(1 / 2 : ℝ), 1 / (t * (1 - t))) = Real.log ((1 - c) / c) := by
  have hep (x : ℝ) (hx : x ∈ Set.uIcc c (1 / 2 : ℝ)) : 0 < x ∧ x < 1 := by
    rw [Set.uIcc_of_le hhalf] at hx
    exact ⟨hc.trans_le hx.1, hx.2.trans_lt (by norm_num)⟩
  have hd (x : ℝ) (hx : x ∈ Set.uIcc c (1 / 2 : ℝ)) :
      HasDerivAt (fun t : ℝ => Real.log t - Real.log (1 - t))
        (1 / (x * (1 - x))) x := by
    obtain ⟨hx₀, hx₁⟩ := hep x hx
    have hnonzero : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx₁)
    have halg : 1 / (x * (1 - x)) = x⁻¹ - (-1) / (1 - x) := by
      field_simp [hx₀.ne', hnonzero]
      ring
    rw [halg]
    exact (Real.hasDerivAt_log hx₀.ne').sub (((hasDerivAt_id x).const_sub 1).log hnonzero)
  have hcont : ContinuousOn (fun t : ℝ => 1 / (t * (1 - t))) (Set.uIcc c (1 / 2)) := by
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
    intro x hx
    obtain ⟨hx₀, hx₁⟩ := hep x hx
    exact mul_ne_zero hx₀.ne' (ne_of_gt (sub_pos.mpr hx₁))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  have hmid : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hn : 1 - c ≠ 0 := by linarith
  rw [Real.log_div hn hc.ne']
  simp only [hmid, sub_self, zero_sub]
  ring

/-- Combining the two tail integrals gives the full switched-sieve coefficient. -/
theorem weighted_semiprime_integral_eq :
    2 * ((∫ t in (19 / 200 : ℝ)..(1 / 2 : ℝ), 1 / (t * (1 - t))) +
      (∫ t in (5 / 16 : ℝ)..(1 / 2 : ℝ), 1 / (t * (1 - t)))) =
      2 * (Real.log ((181 : ℝ) / 19) + Real.log ((11 : ℝ) / 5)) := by
  rw [integral_factor_tail (by norm_num : 0 < (19 / 200 : ℝ)) (by norm_num),
    integral_factor_tail (by norm_num : 0 < (5 / 16 : ℝ)) (by norm_num)]
  norm_num

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
/-- The degree-thirteen Taylor polynomial already exceeds the target. -/
private theorem expPolynomial_lower :
    (1991 : ℝ) / 95 <
      ∑ k ∈ Finset.range 14, ((76063 : ℝ) / 25000) ^ k / (Nat.factorial k : ℝ) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- An upward rounding of twice the real logarithm of the rational factor. -/
theorem doubled_log_upper :
    2 * Real.log ((1991 : ℝ) / 95) < (608504 : ℝ) / 100000 := by
  have hexp : (1991 : ℝ) / 95 < Real.exp (76063 / 25000) :=
    lt_of_lt_of_le expPolynomial_lower (Real.sum_le_exp_of_nonneg (by norm_num) 14)
  have hlog := (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 1991 / 95)).2 hexp
  linarith

/-- The two terms correspond to the sieve cutoffs 19/200 and 5/16. -/
theorem weighted_semiprime_log_upper :
    2 * (Real.log ((181 : ℝ) / 19) + Real.log ((11 : ℝ) / 5)) <
      (608504 : ℝ) / 100000 := by
  rw [← Real.log_mul (by norm_num : (181 : ℝ) / 19 ≠ 0)
    (by norm_num : (11 : ℝ) / 5 ≠ 0)]
  have h : ((181 : ℝ) / 19) * (11 / 5) = 1991 / 95 := by norm_num
  rw [h]
  exact doubled_log_upper

end SophieGermain

/-! A rational polynomial certificate for the normalized lower linear-sieve
    function at 100/19, written in its explicit single-integral form. -/
namespace SieveQuadrature

open MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def coeff (y : ℝ) : ℝ :=
  932315 + 805546*y^1 + 498791*y^2 + 274029*y^3 + 143316*y^4 + 73500*y^5 + 37412*y^6

private def poly (y : ℝ) : ℝ := y*(1-y)*coeff y/10000000

def integrand (y : ℝ) : ℝ :=
  12/(31-12*y) * Real.log ((43-24*y)/19) * Real.log (81/(81-24*y))

private theorem cubicLog (w : ℝ) (h : 0 ≤ w) (h' : w < 1) :
    2*(w+w^3/3) ≤ Real.log ((1+w)/(1-w)) := by
  have H := Real.sum_range_le_log_div h h' 2
  norm_num [Finset.sum_range_succ] at H
  linarith

private theorem algebraicCertificate (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    coeff y * (31-12*y)^4 * (27-4*y)^3 ≤
    10000000*768*((31-12*y)^2+48*(1-y)^2)*(3*(27-4*y)^2+16*y^2) := by
  apply sub_nonneg.mp
  have hd : 0 ≤ 1-y := sub_nonneg.mpr hy'
  have identity : 10000000*768*((31-12*y)^2+48*(1-y)^2)*(3*(27-4*y)^2+16*y^2) -
      coeff y * (31-12*y)^4 * (27-4*y)^3 =
      16774213455*y^0*(1-y)^13 +
      200754649017*y^1*(1-y)^12 +
      1108560204813*y^2*(1-y)^11 +
      3741531197084*y^3*(1-y)^10 +
      8619005775108*y^4*(1-y)^9 +
      14330959231991*y^5*(1-y)^8 +
      17725939271542*y^6*(1-y)^7 +
      361242977880452*y^7*(1-y)^6 +
      1566810922302979*y^8*(1-y)^5 +
      2921803363511707*y^9*(1-y)^4 +
      2910650638433709*y^10*(1-y)^3 +
      1628889600671936*y^11*(1-y)^2 +
      485430274990970*y^12*(1-y)^1 +
      60202577665237*y^13*(1-y)^0 := by unfold coeff; ring
  rw [identity]
  positivity

private theorem poly_le (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) : poly y ≤ integrand y := by
  obtain ⟨hy,hy'⟩ := hy
  have hA : 0 < 31-12*y := by linarith
  have hB : 0 < 27-4*y := by linarith
  have hD : 0 ≤ 1-y := by linarith
  let u := 12*(1-y)/(31-12*y)
  let v := 4*y/(27-4*y)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hu' : u < 1 := by dsimp [u]; apply (div_lt_one hA).mpr; linarith
  have hv' : v < 1 := by dsimp [v]; apply (div_lt_one hB).mpr; linarith
  have huPos : 0 < 1-u := by linarith
  have hvPos : 0 < 1-v := by linarith
  have hOther : 0 < 81-24*y := by linarith
  have huArg : (1+u)/(1-u) = (43-24*y)/19 := by
    apply (div_eq_iff huPos.ne').mpr
    dsimp [u]; field_simp [hA.ne']; ring
  have hvArg : (1+v)/(1-v) = 81/(81-24*y) := by
    apply (div_eq_iff hvPos.ne').mpr
    dsimp [v]
    field_simp [hB.ne', hOther.ne']
    ring_nf
    have hh : 81-y*24 ≠ 0 := by linarith
    field_simp [hh]; ring
  have hL := cubicLog u hu hu'
  have hR := cubicLog v hv hv'
  rw [huArg] at hL
  rw [hvArg] at hR
  have hUp : 0 ≤ 2*(u+u^3/3) := by positivity
  have hVp : 0 ≤ 2*(v+v^3/3) := by positivity
  let den := (31-12*y)^4*(27-4*y)^3
  have hden : 0 < den := by dsimp [den]; positivity
  let scale := y*(1-y)/(10000000*den)
  have hs : 0 ≤ scale := by dsimp [scale]; positivity
  calc
    poly y = scale * (coeff y * (31-12*y)^4 * (27-4*y)^3) := by
      have H : coeff y * (31-12*y)^4 * (27-4*y)^3 = coeff y * den := by
        dsimp [den]; ring
      rw [H]
      dsimp only [poly, scale]
      field_simp [hden.ne']
    _ ≤ scale * (10000000*768*((31-12*y)^2+48*(1-y)^2)*(3*(27-4*y)^2+16*y^2)) :=
      mul_le_mul_of_nonneg_left (algebraicCertificate y hy hy') hs
    _ = (12/(31-12*y))*(2*(u+u^3/3))*(2*(v+v^3/3)) := by
      dsimp [u,v,scale,den]; field_simp [hA.ne', hB.ne']; ring
    _ ≤ integrand y := by
      unfold integrand
      exact mul_le_mul (mul_le_mul_of_nonneg_left hL (by positivity)) hR hVp
        (mul_nonneg (by positivity) (le_trans hUp hL))

private theorem integral_poly : (∫ y in (0:ℝ)..1, poly y) = 329909471/12600000000 := by
  have expand : poly = fun y =>
        ((932315 : ℝ)/10000000)*y^1 +
        ((-126769 : ℝ)/10000000)*y^2 +
        ((-306755 : ℝ)/10000000)*y^3 +
        ((-224762 : ℝ)/10000000)*y^4 +
        ((-130713 : ℝ)/10000000)*y^5 +
        ((-69816 : ℝ)/10000000)*y^6 +
        ((-36088 : ℝ)/10000000)*y^7 +
        ((-37412 : ℝ)/10000000)*y^8 := by funext y; unfold poly coeff; ring
  rw [expand]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- An independently checkable lower bound for the explicit continuous coefficient. -/
theorem lowerDelayCoefficient :
    1476189112571581/10^15 ≤ Real.log (81/19) + ∫ y in (0:ℝ)..1, integrand y := by
  have logBd := Real.sum_range_le_log_div (x := (31:ℝ)/50) (by norm_num) (by norm_num) 16
  norm_num [Finset.sum_range_succ] at logBd
  have hpoly : IntervalIntegrable poly volume 0 1 := by
    apply Continuous.intervalIntegrable; unfold poly coeff; fun_prop
  have hfun : IntervalIntegrable integrand volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    intro y hy
    obtain ⟨hy0, hy1⟩ := hy
    have h1 : 0 < 31-12*y := by linarith
    have h2 : 0 < 43-24*y := by linarith
    have h3 : 0 < 81-24*y := by linarith
    unfold integrand
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have h := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ 1 by norm_num) hpoly hfun poly_le
  rw [integral_poly] at h
  linarith

/-- The same bound in the original exponent variable after the two
    delay integrals are interchanged. -/
theorem lowerDelayOriginal :
    1476189112571581/10^15 ≤ Real.log (81/19) +
      ∫ u in (2:ℝ)..(62/19), Real.log (u-1)/u * Real.log ((81/19)/(1+u)) := by
  let F := fun u : ℝ => Real.log (u-1)/u * Real.log ((81/19)/(1+u))
  have change := intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1)
    F (-24/19) (62/19)
  norm_num [smul_eq_mul] at change
  have point :
      (∫ y in (0:ℝ)..1, integrand y) =
      ∫ y in (0:ℝ)..1, (24/19)*F ((-24/19)*y + 62/19) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] at hy
    obtain ⟨hy0,hy1⟩ := hy
    have hn1 : 31-12*y ≠ 0 := by linarith
    have hn2 : 81-24*y ≠ 0 := by linarith
    have ht : (-24/19)*y+62/19 ≠ 0 := by linarith
    have hu : 1+((-24/19)*y+62/19) ≠ 0 := by linarith
    have h1 : (-24/19)*y+62/19-1 = (43-24*y)/19 := by ring
    have h2 : (81/19)/(1+((-24/19)*y+62/19)) = 81/(81-24*y) := by
      apply (div_eq_div_iff hu hn2).mpr; ring
    dsimp only [F,integrand]
    rw [h1,h2]
    field_simp [hn1,ht]
    ring_nf
    have hh : 62-y*24 ≠ 0 := by linarith
    field_simp [hh]; ring
  rw [intervalIntegral.integral_const_mul] at point
  norm_num at point
  rw [intervalIntegral.integral_symm (a := (2:ℝ)) (b := 62/19)] at change
  change _ ≤ Real.log (81/19) + ∫ u in (2:ℝ)..(62/19), F u
  linarith [lowerDelayCoefficient]

/-- With v = 1/t - 3 the zero-mark triple correction is this integral. -/
theorem zeroMarkTripleUpper :
    (∫ v in (0:ℝ)..(1/5), Real.log (1+v)/(2+v)) ≤ 8818814604406/10^15 := by
  let P := fun v : ℝ => (1/2:ℝ)*v^1 + (-1/2:ℝ)*v^2 + (5/12:ℝ)*v^3 +
    (-7/24:ℝ)*v^4 + (7/32:ℝ)*v^5
  have hP : (∫ v in (0:ℝ)..(1/5), P v) = 8817/1000000 := by
    dsimp only [P]
    simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
      [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hlog : IntervalIntegrable (fun v : ℝ => Real.log (1+v)/(2+v)) volume 0 (1/5) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    intro v hv
    have hv0 := hv.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hPint : IntervalIntegrable P volume 0 (1/5) := by
    apply Continuous.intervalIntegrable; dsimp [P]; fun_prop
  have upper := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ 1/5 by norm_num)
    hlog hPint (show ∀ v ∈ Set.Icc (0:ℝ) (1/5), Real.log (1+v)/(2+v) ≤ P v by
      intro v hv
      have hv0 := hv.1
      let w := v/(2+v)
      have ht : 0 < 2+v := by positivity
      have hw : 0 ≤ w := by dsimp [w]; positivity
      have hw' : w < 1 := by dsimp [w]; apply (div_lt_one ht).mpr; linarith
      have hwS : 0 < 1-w^2 := by nlinarith [mul_pos (sub_pos.mpr hw') (show 0 < 1+w by linarith)]
      have hw1 : 0 < 1-w := by linarith
      have harg : (1+w)/(1-w) = 1+v := by
        apply (div_eq_iff hw1.ne').mpr; dsimp [w]; field_simp [ht.ne']; ring
      have h := Real.log_div_le_sum_range_add hw hw' 2
      rw [harg] at h
      norm_num [Finset.sum_range_succ] at h
      have hprime : Real.log (1+v) ≤ 2*(w+w^3/3+w^5/(1-w^2)) := by linarith
      apply le_trans (div_le_div_of_nonneg_right hprime ht.le)
      apply sub_nonneg.mp
      have heq : P v - (2*(w+w^3/3+w^5/(1-w^2)))/(2+v) =
          v^4*(21*v^6+161*v^5+460*v^4+592*v^3+336*v^2+80*v+64) /
            (96*(v+1)*(v+2)^4) := by
        have hn1 : v+1 ≠ 0 := by positivity
        have hn2 : v+2 ≠ 0 := by positivity
        dsimp only [w] at hwS
        dsimp only [P,w]
        field_simp [ht.ne', hwS.ne', hn1, hn2]
        ring_nf
        have hh : 4+v*4 ≠ 0 := by positivity
        field_simp [hh]; ring
      rw [heq]; positivity)
  rw [hP] at upper
  linarith

end
end SieveQuadrature

namespace SieveTripleIntegrals
open MeasureTheory
noncomputable section

private def taylor (x : ℝ) : ℝ := x^1 - x^2/2 + x^3/3 - x^4/4 + x^5/5 - x^6/6

/-- The derivative of log(1+x) minus its sixth Taylor polynomial
    is x^6/(1+x), nonnegative on the whole interval of application. -/
private theorem remainder_mono : MonotoneOn (fun x : ℝ => Real.log (1+x) - taylor x)
    (Set.Icc (-1/2 : ℝ) (1/2)) := by
  let F := fun x : ℝ => Real.log (1+x) - taylor x
  have derivAt : ∀ x ∈ Set.Icc (-1/2 : ℝ) (1/2), HasDerivAt F (x^6/(1+x)) x := by
    intro x hx
    have h := hx.1
    have hx' : 1+x ≠ 0 := by linarith
    have p := (((((hasDerivAt_pow 1 x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)).sub ((hasDerivAt_pow 4 x).div_const 4)).add
      ((hasDerivAt_pow 5 x).div_const 5)).sub ((hasDerivAt_pow 6 x).div_const 6)
    have d := (((hasDerivAt_id x).const_add 1).log hx').sub p
    convert d using 1 <;> first | rfl | (norm_num; field_simp [hx']; ring)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx =>
    (derivAt x hx).continuousAt.continuousWithinAt)
    (fun x hx => (derivAt x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have hin := interior_subset hx
  change 0 ≤ deriv F x
  rw [(derivAt x hin).deriv]
  have := hin.1
  exact div_nonneg (by positivity) (by linarith)

private def upperPoly (y : ℝ) : ℝ :=
    (-((5/11:ℝ)^1 + (1))/1)*y^0 +
    (-((5/11:ℝ)^2 + (-1))/2)*y^1 +
    (-((5/11:ℝ)^3 + (1))/3)*y^2 +
    (-((5/11:ℝ)^4 + (-1))/4)*y^3 +
    (-((5/11:ℝ)^5 + (1))/5)*y^4 +
    (-((5/11:ℝ)^6 + (-1))/6)*y^5

private theorem ratio_le (y : ℝ) (hy : y ∈ Set.Icc (19/181:ℝ) (5/11)) :
    (Real.log (1-(5/11)*y) - Real.log (1+y))/y ≤ upperPoly y := by
  obtain ⟨h0,h1⟩ := hy
  have hp : 0 < y := by linarith
  have zero : (0:ℝ) ∈ Set.Icc (-1/2:ℝ) (1/2) := by constructor <;> norm_num
  have neg : -(5/11)*y ∈ Set.Icc (-1/2:ℝ) (1/2) := by constructor <;> linarith
  have pos : y ∈ Set.Icc (-1/2:ℝ) (1/2) := by constructor <;> linarith
  have hsmall := remainder_mono neg zero (by linarith)
  have hlarge := remainder_mono zero pos hp.le
  have harg : 1+(-(5/11))*y = 1-(5/11)*y := by ring
  dsimp only at hsmall hlarge
  rw [harg] at hsmall
  norm_num [taylor] at hsmall hlarge
  apply (div_le_iff₀ hp).mpr
  unfold upperPoly
  linarith

/-- The one-mark triple correction after the substitution y=t/(1-t). -/
theorem oneMarkTripleUpper :
    (Real.log (11/5)*Real.log (905/209) +
       ∫ y in (19/181:ℝ)..(5/11),
         (Real.log (1-(5/11)*y) - Real.log (1+y))/y) / 2 ≤
      338451232478108/10^15 := by
  have l1 : Real.log (11/5) ≤ 788458/1000000 := by
    have h := Real.log_div_le_sum_range_add (x := (3:ℝ)/8) (by norm_num) (by norm_num) 16
    norm_num [Finset.sum_range_succ] at h
    linarith
  have l2 : Real.log (905/209) ≤ 1465602/1000000 := by
    have h := Real.log_div_le_sum_range_add (x := (348:ℝ)/557) (by norm_num) (by norm_num) 16
    norm_num [Finset.sum_range_succ] at h
    linarith
  have ll := mul_le_mul l1 l2 (Real.log_nonneg (show (1:ℝ) ≤ 905/209 by norm_num))
    (show (0:ℝ) ≤ 788458/1000000 by norm_num)
  have ih : IntervalIntegrable (fun y : ℝ =>
      (Real.log (1-(5/11)*y)-Real.log (1+y))/y) volume (19/181) (5/11) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    intro y hy
    obtain ⟨hy0,hy1⟩ := hy
    have h : 0 < y := by linarith
    have h' : 0 < 1-(5/11)*y := by linarith
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have iph : IntervalIntegrable upperPoly volume (19/181) (5/11) := by
    apply Continuous.intervalIntegrable; unfold upperPoly; fun_prop
  have hi := intervalIntegral.integral_mono_on (show (19/181:ℝ) ≤ 5/11 by norm_num) ih iph ratio_le
  unfold upperPoly at hi
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow] at hi
  norm_num at hi
  linarith

end
end SieveTripleIntegrals

/-! Rational polynomial majorant for the marked-factor incidence integral. -/
namespace SieveMarkedIntegral
open MeasureTheory
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def integrand (y : ℝ) := 6/(31-12*y) * Real.log ((43-24*y)/19) *
  Real.log (81*(19+24*y)/(19*(81-24*y)))

private def series (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 8, u^(i+1)/(i+1)

private theorem log_error {u : ℝ} (h : |u| ≤ 2/5) :
    |series u + Real.log (1-u)| ≤ 1/2000 := by
  have s := Real.abs_log_sub_add_sum_range_le (lt_of_le_of_lt h (by norm_num)) 8
  change |series u + Real.log (1-u)| ≤ _ at s
  refine s.trans ((div_le_iff₀ (by linarith : 0 < 1-|u|)).2 ?_)
  have hp := pow_le_pow_left₀ (abs_nonneg u) h 9
  norm_num at hp ⊢
  linarith

private def u (y : ℝ) := (24*y-12)/31
private def v (y : ℝ) := (24*y-12)/69
private def left (y : ℝ) := 489549/1000000 - series (u y) + 1/2000
private def right (y : ℝ) := 649891/1000000 - series (-u y) + series (v y) + 2/2000

private theorem left_upper {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    Real.log ((43-24*y)/19) ≤ left y := by
  obtain ⟨h0,h1⟩ := hy
  have hu : |u y| ≤ 2/5 := by rw [abs_le]; unfold u; constructor <;> linarith
  have hr := (abs_le.mp (log_error hu)).2
  have hl := Real.log_div_le_sum_range_add (x := (6:ℝ)/25) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hl
  have eq : (43-24*y)/19 = (31/19)*(1-u y) := by unfold u; ring
  have pos : 0 < 1-u y := by unfold u; linarith
  rw [eq, Real.log_mul (by norm_num) pos.ne']
  unfold left
  linarith

private theorem right_upper {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    Real.log (81*(19+24*y)/(19*(81-24*y))) ≤ right y := by
  obtain ⟨h0,h1⟩ := hy
  have hu : |-(u y)| ≤ 2/5 := by rw [abs_neg, abs_le]; unfold u; constructor <;> linarith
  have hv : |v y| ≤ 2/5 := by rw [abs_le]; unfold v; constructor <;> linarith
  have ha := (abs_le.mp (log_error hu)).2
  have hb := (abs_le.mp (log_error hv)).1
  have hl := Real.log_div_le_sum_range_add (x := (200:ℝ)/637) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hl
  have hp : 0 < 81-24*y := by linarith
  have hpu : 0 < 1- -(u y) := by unfold u; linarith
  have hpv : 0 < 1-v y := by unfold v; linarith
  have eq : 81*(19+24*y)/(19*(81-24*y)) = ((837/437)*(1- -(u y)))/(1-v y) := by
    have eqv : 1-v y = (81-24*y)/69 := by unfold v; ring
    rw [eqv]
    unfold u
    field_simp [hp.ne']
    ring
  rw [eq, Real.log_div (mul_pos (by norm_num) hpu).ne' hpv.ne',
    Real.log_mul (by norm_num) hpu.ne']
  unfold right
  linarith

private def geom (y : ℝ) := 6/31*((∑ i ∈ Finset.range 7, (12*y/31)^i) + 1/450)

private theorem geom_upper {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    6/(31-12*y) ≤ geom y := by
  obtain ⟨h0,h1⟩ := hy
  have hp : 0 < 31-12*y := by linarith
  have hpow := pow_le_pow_left₀ h0 h1 7
  norm_num at hpow
  apply (div_le_iff₀ hp).2
  unfold geom
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  ring_nf at hpow ⊢
  linarith

private def majorant (y : ℝ) := geom y * left y * right y

private theorem majorizes (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    integrand y ≤ majorant y := by
  have h0 := hy.1
  have h1 := hy.2
  have ha := left_upper hy
  have hb := right_upper hy
  have hp : 0 < 31-12*y := by linarith
  have hp' : 0 < 81-24*y := by linarith
  have hla : 0 ≤ Real.log ((43-24*y)/19) := Real.log_nonneg (by linarith)
  have hrb : 0 ≤ Real.log (81*(19+24*y)/(19*(81-24*y))) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have hg := geom_upper hy
  have hg0 : 0 ≤ geom y := le_trans (by positivity) hg
  exact mul_le_mul (mul_le_mul hg ha hla hg0) hb hrb (mul_nonneg hg0 (hla.trans ha))


private theorem integral_majorant : (∫ y in (0:ℝ)..1, majorant y) ≤ 5305/100000 := by
  have expand : majorant = fun y => ((1063280492447481716969810395857244541608315526801 : ℝ)/6489762845739614949454245691355581241925000000000000)*y^0 +
    ((248528753007409499243886220872307480902926360733977 : ℝ)/1005913241089640317165408082160115092498375000000000)*y^1 +
    ((-65054072468435917377613190814832543051361423066003 : ℝ)/338949026888900541653561418988734433341843750000000)*y^2 +
    ((11336358390846839207526978010171928776206169437457379 : ℝ)/181252992128839564649241968804225738229550945312500000)*y^3 +
    ((-57668026593491055840854505647592732198483251158942621 : ℝ)/468236896332835542010541752744249823759673275390625000)*y^4 +
    ((165314818274562317383620205878721872425867395509236137 : ℝ)/3628835946579475450581698583767936134137467884277343750)*y^5 +
    ((-240575182049546536193623831681256974970444270871917458 : ℝ)/7336559631128069932697781919356914358147489418212890625)*y^6 +
    ((-388605628078097247674725587048894373202382281637888 : ℝ)/29998377158390330391475374959148272042203067843359375)*y^7 +
    ((1632877755663217007282624432325685748157125582860288 : ℝ)/89995131475170991174426124877444816126609203530078125)*y^8 +
    ((-112001010731658700570950361637501028804606733287424 : ℝ)/5999675431678066078295074991829654408440613568671875)*y^9 +
    ((72153319899855690063740723407101602959373947502592 : ℝ)/5999675431678066078295074991829654408440613568671875)*y^10 +
    ((-54471922544055906911652981388379921121168888692736 : ℝ)/5999675431678066078295074991829654408440613568671875)*y^11 +
    ((6022198824957846579233149628312271823871271763968 : ℝ)/1199935086335613215659014998365930881688122713734375)*y^12 +
    ((-24362469967118682429683264341276795152088694784 : ℝ)/10434218142048810570947956507529833753809762728125)*y^13 +
    ((874060703483907140888436296981416044993510899712 : ℝ)/1199935086335613215659014998365930881688122713734375)*y^14 +
    ((-11792049785768148625940876492141797872500736 : ℝ)/76795845525479245802176959895419576428039853679)*y^15 +
    ((1931711110810685833961793611301087237636096 : ℝ)/76795845525479245802176959895419576428039853679)*y^16 +
    ((-1192353744497466779999220908925129389506560 : ℝ)/76795845525479245802176959895419576428039853679)*y^17 +
    ((926512652613248814155120130811105168588800 : ℝ)/76795845525479245802176959895419576428039853679)*y^18 +
    ((-503814597889760872969649776614945199226880 : ℝ)/76795845525479245802176959895419576428039853679)*y^19 +
    ((237649875871126356751409478582045297868800 : ℝ)/76795845525479245802176959895419576428039853679)*y^20 +
    ((-10069416532329037086444585670216463155200 : ℝ)/10970835075068463686025279985059939489719979097)*y^21 +
    ((265179405362643872793520554294588211200 : ℝ)/1567262153581209098003611426437134212817139871)*y^22 := by
    funext y
    unfold majorant geom left right series u v
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_succ, Nat.cast_zero]
    ring
  rw [expand]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- Continuous marked-factor correction in the transformed integral coordinate. -/
theorem markedCoefficientUpper :
    Real.log (135/19)/2 + (∫ y in (0:ℝ)..1, integrand y) ≤ 1033482388239341/10^15 := by
  have logBd := Real.log_div_le_sum_range_add (x := (58:ℝ)/77) (by norm_num) (by norm_num) 28
  norm_num [Finset.sum_range_succ] at logBd
  have hmaj : IntervalIntegrable majorant volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold majorant geom left right series u v
    fun_prop
  have hint : IntervalIntegrable integrand volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    intro y hy
    obtain ⟨h0,h1⟩ := hy
    have hp : 0 < 31-12*y := by linarith
    have hp' : 0 < 43-24*y := by linarith
    have hq : 0 < 81-24*y := by linarith
    have hq' : 0 < 19+24*y := by linarith
    unfold integrand
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have h := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ 1 by norm_num) hint hmaj majorizes
  linarith only [logBd, h, integral_majorant]

end
end SieveMarkedIntegral

namespace SGSwitchClass

/-- A reduced progression for the companion combines the input progression
and a divisor of the input. The equivalence holds for every natural input. -/
theorem reduced_progression {Q c m : ℕ} (hQ : 0 < Q) (hm : 0 < m)
    (hdis : Q.Coprime m) (hc : (2*c+1).Coprime Q) :
    ∃ a < 2*(Q*m), a.Coprime (2*(Q*m)) ∧ ∀ p : ℕ,
      (p ≡ c [MOD Q] ∧ m ∣ p) ↔ 2*p+1 ≡ a [MOD 2*(Q*m)] := by
  let z := Nat.chineseRemainder hdis c 0
  have zQ : (z:ℕ) ≡ c [MOD Q] := z.prop.1
  have zm : (z:ℕ) ≡ 0 [MOD m] := z.prop.2
  have hz : (z:ℕ) < Q*m := Nat.chineseRemainder_lt_mul hdis c 0 hQ.ne' hm.ne'
  have h2 : (2*(z:ℕ)+1).Coprime 2 := by
    rw [Nat.add_comm, Nat.coprime_add_mul_left_left]
    simp
  have hzQ : (2*(z:ℕ)+1).Coprime Q := by
    change Nat.gcd _ _ = 1
    rw [((zQ.mul_left 2).add_right 1).gcd_eq]
    exact hc
  have hzm : (2*(z:ℕ)+1).Coprime m := by
    change Nat.gcd _ _ = 1
    rw [((zm.mul_left 2).add_right 1).gcd_eq]
    simp
  refine ⟨2*(z:ℕ)+1, by omega, Nat.coprime_mul_iff_right.mpr ⟨h2,
    Nat.coprime_mul_iff_right.mpr ⟨hzQ,hzm⟩⟩, ?_⟩
  intro p
  constructor
  · rintro ⟨hpQ, hpm⟩
    have hp : p ≡ z [MOD Q*m] := Nat.chineseRemainder_modEq_unique hdis hpQ
      (Nat.modEq_zero_iff_dvd.mpr hpm)
    exact (hp.mul_left' 2).add_right 1
  · intro hp
    have hz' : p ≡ z [MOD Q*m] := Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
      (Nat.ModEq.add_right_cancel' 1 hp)
    obtain ⟨hpQ,hpm⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hdis).mpr hz'
    exact ⟨hpQ.trans zQ, Nat.modEq_zero_iff_dvd.mp (hpm.trans zm)⟩

end SGSwitchClass

/-! A finite two-moment criterion for prime pairs.
For a prime input p take the exponent to be Ω(2p+1) − 1. Then evaluating
at zero retains exactly the rows for which 2p+1 is prime. Nonnegative
weights can include the normalization and the factor (log log x)⁻ᵉ.
The estimates at 1/4 and 1/2 in the final theorem are hypotheses. -/

namespace SGMoment

open scoped BigOperators

noncomputable def moment {ι : Type*} (rows : Finset ι) (weight : ι → ℝ)
    (exponent : ι → ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ rows, weight i * t ^ exponent i

def companionExponent (p : ℕ) : ℕ :=
  ArithmeticFunction.cardFactors (2 * p + 1) - 1

/-- For actual prime inputs the constant term is precisely the
weighted sum over Sophie Germain primes in the supplied finite set. -/
theorem prime_input_moment_zero (inputs : Finset ℕ) (weight : ℕ → ℝ) :
    moment (inputs.filter Nat.Prime) weight companionExponent 0 =
      ∑ p ∈ inputs.filter Nat.Prime, if (2 * p + 1).Prime then weight p else 0 := by
  unfold moment
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  have hs : 1 < 2 * p + 1 := by have := hp'.pos; omega
  have hn := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hs
  by_cases hprime : (2 * p + 1).Prime
  · simp [companionExponent, ArithmeticFunction.cardFactors_apply_prime hprime, hprime]
  · have hne := mt ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hprime
    have he : companionExponent p ≠ 0 := by unfold companionExponent; omega
    simp [hprime, zero_pow he]

private theorem row_bound (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    2 * t ^ n - (2 * t) ^ n ≤ (0 : ℝ) ^ n := by
  cases n with
  | zero => norm_num
  | succ k =>
    have hpow : t ^ k ≤ (2 * t) ^ k :=
      pow_le_pow_left₀ ht (by linarith) k
    simp only [pow_succ, mul_zero]
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hpow)]

/-- The degree-one terms cancel. All higher-degree terms contribute
nonpositively, so the signed difference bounds the degree-zero mass. -/
theorem two_moment_lower {ι : Type*} (rows : Finset ι) (weight : ι → ℝ)
    (exponent : ι → ℕ) (hw : ∀ i ∈ rows, 0 ≤ weight i)
    {t : ℝ} (ht : 0 ≤ t) :
    2 * moment rows weight exponent t - moment rows weight exponent (2 * t) ≤
      moment rows weight exponent 0 := by
  unfold moment
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  calc
    2 * (weight i * t ^ exponent i) - weight i * (2 * t) ^ exponent i =
      weight i * (2 * t ^ exponent i - (2 * t) ^ exponent i) := by ring
    _ ≤ weight i * 0 ^ exponent i :=
      mul_le_mul_of_nonneg_left (row_bound (exponent i) ht) (hw i hi)

private theorem tail_row (n : ℕ) {t R : ℝ} (ht : 0 ≤ t) (hR : 2 * t ≤ R) :
    R ^ 2 * (0 ^ n - (2 * t ^ n - (2 * t) ^ n)) ≤ (2 * t) ^ 2 * R ^ n := by
  have hpos : 0 ≤ 2 * t := by linarith
  cases n with
  | zero =>
    norm_num
    positivity
  | succ n =>
    cases n with
    | zero =>
      have hp := mul_nonneg (sq_nonneg (2 * t)) (hpos.trans hR)
      simpa using hp
    | succ k =>
      have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hR k)
        (mul_nonneg (sq_nonneg (2 * t)) (sq_nonneg R))
      have ht' := mul_nonneg (sq_nonneg R) (pow_nonneg ht (k + 2))
      simp only [pow_succ, mul_zero] at ht' ⊢
      nlinarith only [hp, ht']

/-- A larger moment bounds the entire residual contribution after
the semiprimes cancel. For R > 0 the relative factor is (2t/R)². -/
theorem two_moment_error {ι : Type*} (rows : Finset ι) (weight : ι → ℝ)
    (exponent : ι → ℕ) (hw : ∀ i ∈ rows, 0 ≤ weight i)
    {t R : ℝ} (ht : 0 ≤ t) (hR : 2 * t ≤ R) :
    R ^ 2 * (moment rows weight exponent 0 -
      (2 * moment rows weight exponent t - moment rows weight exponent (2 * t))) ≤
      (2 * t) ^ 2 * moment rows weight exponent R := by
  unfold moment
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left (tail_row (exponent i) ht hR) (hw i hi)
  linarith only [h]

/-- Among two evaluations with coefficients summing to one, the
coefficients 2 and −1 are the unique choice cancelling every linear row. -/
theorem unique_linear_cancellation (a : ℝ) :
    (∀ t : ℝ, a * t + (1 - a) * (2 * t) = 0) ↔ a = 2 := by
  constructor
  · intro h
    have h₁ := h 1
    linarith
  · rintro rfl t
    ring

/-- Under pointwise relative estimates, the exact margin furnished by
the two-moment lower bound is explicit for every nonnegative t. -/
theorem relative_error_margin {ι : Type*} (rows : Finset ι) (weight : ι → ℝ)
    (exponent : ι → ℕ) (hw : ∀ i ∈ rows, 0 ≤ weight i)
    (K d t : ℝ) (ht : 0 ≤ t)
    (lower : (1 - d) * K * Real.exp t ≤ moment rows weight exponent t)
    (upper : moment rows weight exponent (2 * t) ≤ (1 + d) * K * Real.exp (2 * t)) :
    K * Real.exp t * (2 * (1 - d) - (1 + d) * Real.exp t) ≤
      moment rows weight exponent 0 := by
  have eq : Real.exp (2 * t) = Real.exp t * Real.exp t := by
    rw [two_mul, Real.exp_add]
  rw [eq] at upper
  have b := two_moment_lower rows weight exponent hw ht
  nlinarith

/-- The threshold is exact for positivity of the displayed margin. -/
theorem margin_pos_iff (d t : ℝ) :
    0 < 2 * (1 - d) - (1 + d) * Real.exp t ↔
      d < (2 - Real.exp t) / (2 + Real.exp t) := by
  rw [lt_div_iff₀ (show 0 < 2 + Real.exp t by linarith [Real.exp_pos t])]
  constructor <;> intro h <;> linarith only [h]

/-- Twenty percent one-sided relative errors at the two indicated
arguments still leave an explicit positive margin when K > 0. -/
theorem fifth_error_margin {ι : Type*} (rows : Finset ι) (weight : ι → ℝ)
    (exponent : ι → ℕ) (hw : ∀ i ∈ rows, 0 ≤ weight i)
    (K : ℝ) (hK : 0 ≤ K)
    (lower : (4 / 5 : ℝ) * K * Real.exp (1 / 4) ≤ moment rows weight exponent (1 / 4))
    (upper : moment rows weight exponent (1 / 2) ≤ (6 / 5 : ℝ) * K * Real.exp (1 / 2)) :
    K * Real.exp (1 / 4) / 40 ≤ moment rows weight exponent 0 := by
  have he : Real.exp (1 / 4 : ℝ) ≤ 21 / 16 := by
    have h := (abs_le.mp
      (Real.abs_exp_sub_one_sub_id_le (x := (1 / 4 : ℝ)) (by norm_num))).2
    linarith
  have half : Real.exp (1 / 2 : ℝ) = Real.exp (1 / 4) * Real.exp (1 / 4) := by
    rw [← Real.exp_add]
    norm_num
  have sign := mul_nonneg (mul_nonneg hK (Real.exp_pos (1 / 4)).le) (sub_nonneg.mpr he)
  have bound := two_moment_lower rows weight exponent hw (t := (1 / 4 : ℝ)) (by norm_num)
  rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num] at bound
  rw [half] at upper
  nlinarith

end SGMoment

/-! Summing a Dirichlet convolution with the reciprocal function.
The error bound is independent of the upper endpoint. -/

namespace SGHarmonic

open scoped BigOperators
open Finset

noncomputable def reciprocal : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ)⁻¹, by simp⟩

theorem convolution_sum (h : ArithmeticFunction ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (h * reciprocal) n =
      ∑ d ∈ Ioc 0 N, h d * (harmonic (N / d) : ℝ) := by
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  refine sum_congr rfl fun d _ => congrArg (h d * ·) ?_
  change (∑ m ∈ Ioc 0 (N / d), (m : ℝ)⁻¹) = _
  have sets : Ioc 0 (N / d) = Icc 1 (N / d) := by
    ext m
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [sets, harmonic_eq_sum_Icc, Rat.cast_sum]
  simp

private theorem kernel_error {N d : ℕ} (hN : 0 < N) (hd : 0 < d) :
    |(harmonic (N / d) : ℝ) - Real.log N| ≤ 1 + Real.log d := by
  have ld := Real.log_natCast_nonneg d
  have hr : (0 : ℝ) < N := by exact_mod_cast hN
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hdN : d ≤ N
  · have hy : (1 : ℝ) ≤ (N : ℝ) / d :=
      (one_le_div hd').2 (by exact_mod_cast hdN)
    have lo := log_le_harmonic_floor ((N : ℝ) / d) (zero_le_one.trans hy)
    have hi := harmonic_floor_le_one_add_log ((N : ℝ) / d) hy
    have floor_eq : ⌊(N : ℝ) / d⌋₊ = N / d := by
      apply (Nat.floor_eq_iff (zero_le_one.trans hy)).2
      constructor
      · apply (le_div_iff₀ hd').2
        exact_mod_cast Nat.div_mul_le_self N d
      · apply (div_lt_iff₀ hd').2
        exact_mod_cast (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self (N / d))
    rw [floor_eq, Real.log_div hr.ne' hd'.ne'] at lo hi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hn : N < d := Nat.lt_of_not_ge hdN
    have hl := Real.log_le_log hr (show (N : ℝ) ≤ d by exact_mod_cast hn.le)
    rw [Nat.div_eq_of_lt hn]
    simpa [abs_of_nonneg (Real.log_natCast_nonneg N)] using
      (show Real.log N ≤ 1 + Real.log d by linarith)

private theorem log_weight {n : ℕ} (hn : 0 < n) :
    1 + Real.log n ≤ 2 * Real.log (2 * (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
  rw [Real.log_mul (by norm_num) hn'.ne']
  linarith [Real.log_natCast_nonneg n]

/-- If ∑ |h(n)| log(2n) is finite, the summatory convolution equals
(∑ h(n)) log N up to at most twice that weighted absolute sum. -/
theorem bounded_remainder (h : ArithmeticFunction ℝ)
    (hs : Summable (fun n : ℕ => |h n| * Real.log (2 * (n : ℝ))))
    {N : ℕ} (hN : 0 < N) :
    |(∑ n ∈ Ioc 0 N, (h * reciprocal) n) - (∑' n : ℕ, h n) * Real.log N| ≤
      2 * ∑' n : ℕ, |h n| * Real.log (2 * (n : ℝ)) := by
  let F (n : ℕ) : ℝ := h n * (harmonic (N / n) : ℝ)
  have supportF (n : ℕ) (hn : n ∉ Ioc 0 N) : F n = 0 := by
    by_cases hzero : n = 0
    · simp [F, hzero]
    · have hlt : N < n := by
        by_contra! hh
        exact hn (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hzero, hh⟩)
      simp [F, Nat.div_eq_of_lt hlt]
  have sF : Summable F := summable_of_ne_finset_zero supportF
  have doubleSum := hs.mul_left 2
  have sh : Summable (fun n : ℕ => h n) := by
    apply Summable.of_norm_bounded doubleSum
    intro n
    rcases n.eq_zero_or_pos with hzero | hn
    · simp [hzero]
    · rw [Real.norm_eq_abs]
      have hl := log_weight hn
      have bound := mul_le_mul_of_nonneg_left
        (show 1 ≤ 2 * Real.log (2 * (n : ℝ)) by linarith [Real.log_natCast_nonneg n])
        (abs_nonneg (h n))
      linarith only [bound]
  have pointwise (n : ℕ) : ‖F n - h n * Real.log N‖ ≤
      2 * (|h n| * Real.log (2 * (n : ℝ))) := by
    rcases n.eq_zero_or_pos with hzero | hn
    · simp [F, hzero]
    · change ‖h n * (harmonic (N / n) : ℝ) - h n * Real.log N‖ ≤ _
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      have hbound := mul_le_mul_of_nonneg_left
        ((kernel_error hN hn).trans (log_weight hn)) (abs_nonneg (h n))
      linarith only [hbound]
  have total := tsum_of_norm_bounded doubleSum.hasSum pointwise
  rw [Real.norm_eq_abs, sF.tsum_sub (sh.mul_right (Real.log N)),
    sh.tsum_mul_right, hs.tsum_mul_left, tsum_eq_sum supportF] at total
  rw [convolution_sum]
  exact total

end SGHarmonic

/-! The results named `lower_from_sieve` and `upper_from_switching` explicitly
list the **analytic estimates still needed**. The finite deductions and
rounding of coefficients are proved below. The variable Q is a modulus;
W is the weighted count. All logarithms are natural. -/
namespace SophieGermain

open Filter
open scoped BigOperators
noncomputable section

/-- Natural endpoints allow intervals in (X,2X], including the full dyad. -/
structure Window (X : ℕ) where
  lo : ℕ
  hi : ℕ
  left : X ≤ lo
  ordered : lo ≤ hi
  right : hi ≤ 2 * X

def cap (X : ℕ) := 4 * X + 1
def companion (p : ℕ) := 2 * p + 1
def factors (p : ℕ) := (companion p).primeFactorsList
def marks (X p : ℕ) := ((factors p).filter (fun r => decide (r ^ 16 < (cap X) ^ 5))).length

/-- Distinct factors only, with the cutoff r ≥ (4X+1)^(19/200) imposed exactly. -/
def rows {X : ℕ} (v : Window X) (Q c : ℕ) : Finset ℕ :=
  (Finset.Ioc v.lo v.hi).filter (fun p =>
    p.Prime ∧ p % Q = c ∧ (factors p).Nodup ∧
      ∀ r ∈ factors p, (cap X) ^ 19 ≤ r ^ 200)

private def bit (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

structure Counts where
  rough : ℕ
  marked : ℕ
  tripleOne : ℕ
  tripleZero : ℕ
  prime : ℕ
  semiA : ℕ
  semiB : ℕ

def counts {X : ℕ} (v : Window X) (Q c : ℕ) : Counts :=
  let s := rows v Q c
  { rough := s.card
    marked := ∑ p ∈ s, marks X p
    tripleOne := ∑ p ∈ s, bit ((factors p).length = 3 ∧ marks X p = 1)
    tripleZero := ∑ p ∈ s, bit ((factors p).length = 3 ∧ marks X p = 0)
    prime := ∑ p ∈ s, bit ((factors p).length = 1)
    semiA := ∑ p ∈ s, bit ((factors p).length = 2)
    semiB := ∑ p ∈ s, bit ((factors p).length = 2 ∧ marks X p = 0) }

/-- semiB is the subset with both factors at least (4X+1)^(5/16). -/
def Counts.Ew (t : Counts) : ℝ := (t.semiA + (t.semiB : ℝ)) / 2
def Counts.W (t : Counts) : ℝ := t.prime + t.Ew

theorem weighted_complement (t : Counts) :
    2 * t.W - (t.prime + (t.semiA : ℝ)) = t.prime + (t.semiB : ℝ) := by
  unfold Counts.W Counts.Ew
  ring

/-- Raw switched source. Composite inputs are included until the upper sieve
is applied. The Boolean selects the larger of the two lower cutoffs. -/
def switchPool {X : ℕ} (v : Window X) (Q c : ℕ) (high : Bool) : Finset ℕ :=
  (Finset.Ioc v.lo v.hi).filter fun p =>
    p % Q = c ∧ (factors p).Nodup ∧
      (∀ r ∈ factors p, (cap X)^19 ≤ r^200) ∧
      (factors p).length = 2 ∧ (high = true → marks X p = 0)

theorem switchPool_prime_mass {X : ℕ} (v : Window X) (Q c : ℕ) (high : Bool) :
    ((if high then (counts v Q c).semiB else (counts v Q c).semiA : ℕ) : ℝ) =
      ∑ p ∈ switchPool v Q c high, if p.Prime then (1:ℝ) else 0 := by
  cases high <;>
    simp only [counts, rows, switchPool, Bool.false_eq_true,
      if_true, if_false, true_implies, false_implies, and_true, Finset.sum_filter,
      Nat.cast_sum, bit] <;>
    apply Finset.sum_congr rfl <;> intro p hp <;> split_ifs <;> simp_all

theorem finite_switch_upper {X : ℕ} (v : Window X) (Q c : ℕ)
    (high : Bool) (ds : Finset ℕ) (w : ℕ → ℝ) (h1 : 1 ∈ ds) (hw : w 1 = 1)
    (hs : ∀ p ∈ switchPool v Q c high, ∀ d ∈ ds, d < p) :
    ((if high then (counts v Q c).semiB else (counts v Q c).semiA : ℕ) : ℝ) ≤
      ∑ d ∈ ds, ∑ e ∈ ds, (w d * w e) *
        ∑ p ∈ switchPool v Q c high, if d ∣ p ∧ e ∣ p then (1:ℝ) else 0 := by
  rw [switchPool_prime_mass, ← switched_majorant_expand]
  exact switched_finite_majorant _ _ _ h1 hw hs

/-- A choice of upper sieve weights and an approximation to the number of
raw rows divisible by each pair of moduli. All approximation errors below
are evaluated against the actual finite set of candidates. -/
structure SwitchData (pool : Finset ℕ) where
  divisors : Finset ℕ
  weight : ℕ → ℝ
  model : ℕ → ℕ → ℝ
  one_mem : 1 ∈ divisors
  one_weight : weight 1 = 1
  supported : ∀ p ∈ pool, ∀ d ∈ divisors, d < p

def SwitchData.main {pool : Finset ℕ} (d : SwitchData pool) : ℝ :=
  ∑ u ∈ d.divisors, ∑ v ∈ d.divisors, d.weight u * d.weight v * d.model u v

def SwitchData.error {pool : Finset ℕ} (d : SwitchData pool) : ℝ :=
  ∑ u ∈ d.divisors, ∑ v ∈ d.divisors, |d.weight u * d.weight v| *
    |(∑ p ∈ pool, if u ∣ p ∧ v ∣ p then (1:ℝ) else 0) - d.model u v|

theorem finite_switch_with_error {X : ℕ} (v : Window X) (Q c : ℕ) (high : Bool)
    (d : SwitchData (switchPool v Q c high)) :
    ((if high then (counts v Q c).semiB else (counts v Q c).semiA : ℕ) : ℝ) ≤
      d.main + d.error := by
  rw [switchPool_prime_mass]
  simpa only [SwitchData.main, SwitchData.error, Finset.sum_add_distrib] using
    switched_finite_with_errors _ _ _ _ d.one_mem d.one_weight d.supported

theorem singleton_iff_prime {p : ℕ} :
    (factors p).length = 1 ↔ (companion p).Prime := by
  exact ArithmeticFunction.cardFactors_eq_one_iff_prime

theorem genuine_mem_rows {X p : ℕ} (v : Window X) (Q c : ℕ)
    (hi : p ∈ Finset.Ioc v.lo v.hi) (hp : p.Prime) (hc : p % Q = c)
    (hD : (companion p).Prime) : p ∈ rows v Q c := by
  have hpI := (Finset.mem_Ioc.mp hi).1
  have hx : cap X ≤ 2 * companion p := by
    have := v.left; simp only [cap, companion]; omega
  have hd := hD.two_le
  have hxx : cap X ≤ (companion p)^2 := by nlinarith
  have hh := Nat.pow_le_pow_left hxx 19
  rw [← Nat.pow_mul] at hh
  have hrough : (cap X)^19 ≤ (companion p)^200 :=
    hh.trans (Nat.pow_le_pow_right (by omega) (by decide))
  apply Finset.mem_filter.mpr
  exact ⟨hi, hp, hc, by simp [factors, Nat.primeFactorsList_prime hD],
    by simpa [factors, Nat.primeFactorsList_prime hD] using hrough⟩

private theorem four_implies_two {X p : ℕ} {v : Window X} {Q c : ℕ}
    (hp : p ∈ rows v Q c) (h : 4 ≤ (factors p).length) : 2 ≤ marks X p := by
  obtain ⟨hpI, _, _, _, rough⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hpI
  have hX : 0 < X := by have := v.left; have := v.right; omega
  have bound : companion p ≤ cap X := by
    have := v.right
    simp only [companion, cap]; omega
  have hsort := (Nat.primeFactorsList_sorted (companion p)).pairwise
  have hprod := Nat.prod_primeFactorsList (n := companion p) (by simp [companion])
  change (factors p).Pairwise (· ≤ ·) at hsort
  change (factors p).prod = companion p at hprod
  unfold marks
  generalize he : factors p = fs at h hsort hprod rough ⊢
  cases fs with
  | nil => simp at h
  | cons r fs =>
    cases fs with
    | nil => simp at h
    | cons s fs =>
      cases fs with
      | nil => simp at h
      | cons t fs =>
        cases fs with
        | nil => simp at h
        | cons u rest =>
          simp only [List.pairwise_cons] at hsort
          have hx : 1 < cap X := by simp [cap]; omega
          have hpos : 0 < rest.prod := by
            apply List.prod_pos
            intro k hk
            apply Nat.pos_of_mem_primeFactorsList (n := companion p)
            change k ∈ factors p; simp [he, hk]
          have hsize : r*s*t*u ≤ cap X := by
            calc r*s*t*u ≤ (r*s*t*u)*rest.prod := Nat.le_mul_of_pos_right _ hpos
                 _ = companion p := by simpa [mul_assoc] using hprod
                 _ ≤ cap X := bound
          obtain ⟨hr, hs⟩ := SieveWeights.first_two_marked_of_four hx
            (hsort.1 s (by simp)) (hsort.2.1 t (by simp))
            (hsort.2.2.1 u (by simp)) hsize (rough r (by simp))
          change r^16 < (cap X)^5 at hr
          change s^16 < (cap X)^5 at hs
          simp [List.filter_cons, hr, hs]

private theorem row_arithmetic (n k : ℕ) (npos : 0 < n) (four : 4 ≤ n → 2 ≤ k) :
    2 ≤ k + bit (n = 3 ∧ k = 1) + 2 * bit (n = 3 ∧ k = 0) +
      2 * bit (n = 1) + bit (n = 2) + bit (n = 2 ∧ k = 0) := by
  unfold bit
  split_ifs <;> omega

/-- The finite lower sieve reduces to exactly four estimates: rough numbers,
half the marked-factor incidence count, singly marked triples, unmarked triples. -/
theorem finite_minorant {X : ℕ} (v : Window X) (Q c : ℕ) :
    let t := counts v Q c
    (t.rough : ℝ) - t.marked / 2 - t.tripleOne / 2 - t.tripleZero ≤ t.W := by
  let s := rows v Q c
  have H := Finset.sum_le_sum (s := s) (fun p hp => row_arithmetic
    (factors p).length (marks X p) (by
      have hI := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      change 0 < ArithmeticFunction.cardFactors (companion p)
      apply ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr
      dsimp [companion]; omega) (four_implies_two hp))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    smul_eq_mul] at H
  let t := counts v Q c
  have hh : t.rough * 2 ≤ t.marked + t.tripleOne + 2 * t.tripleZero +
      2 * t.prime + t.semiA + t.semiB := H
  have hhR : (t.rough : ℝ) * 2 ≤ t.marked + (t.tripleOne : ℝ) +
      2 * (t.tripleZero : ℝ) + 2 * (t.prime : ℝ) + t.semiA + t.semiB := by exact_mod_cast hh
  change (t.rough : ℝ) - t.marked / 2 - t.tripleOne / 2 - t.tripleZero ≤ t.W
  unfold Counts.W Counts.Ew
  linarith

/- The indicated terms are multiplied by 4 in the normalization B=κh/(log x)^2. -/
def sieveBase : ℝ := 4 * 1476189112571581 / 10^15
def markedLoss : ℝ := 4 * 1033482388239341 / 10^15
def oneLoss : ℝ := 4 * 338451232478108 / 10^15
def zeroLoss : ℝ := 4 * 8818814604406 / 10^15
def lowerCoeff : ℝ := 381746708998904 / 10^15
def upperCoeff : ℝ := 2 * (Real.log ((181 : ℝ)/19) + Real.log ((11 : ℝ)/5))

theorem lower_arithmetic : sieveBase - markedLoss - oneLoss - zeroLoss = lowerCoeff := by
  norm_num [sieveBase, markedLoss, oneLoss, zeroLoss, lowerCoeff]

private def eulerFactor (k : ℕ) : ℝ :=
  if (k+3).Prime then 1 - 1/((k:ℝ)+2)^2 else 1

/-- Partial Euler products including the primes from 3 through n+2. -/
def partialConstant : ℕ → ℝ
  | 0 => 1
  | n+1 => partialConstant n * eulerFactor n

private theorem factor_bounds (k : ℕ) :
    1 - 1/((k:ℝ)+2)^2 ≤ eulerFactor k ∧ eulerFactor k ≤ 1 := by
  have hn : 0 ≤ 1/((k:ℝ)+2)^2 := by positivity
  unfold eulerFactor
  split <;> constructor <;> linarith

theorem partial_bounds (n : ℕ) :
    ((n:ℝ)+2)/(2*((n:ℝ)+1)) ≤ partialConstant n ∧ partialConstant n ≤ 1 := by
  induction n with
  | zero => norm_num [partialConstant]
  | succ n ih =>
    have hn : 0 ≤ (n:ℝ) := by positivity
    have f := factor_bounds n
    have h : 0 ≤ 1 - 1/((n:ℝ)+2)^2 := by
      rw [sub_nonneg, div_le_one (by positivity)]
      nlinarith [sq_nonneg (n:ℝ)]
    have inn : 0 ≤ partialConstant n := le_trans (by positivity) ih.1
    have prod := mul_le_mul ih.1 f.1 h inn
    have eq : (((n:ℝ)+2)/(2*((n:ℝ)+1))) * (1-1/((n:ℝ)+2)^2) =
        ((n:ℝ)+3)/(2*((n:ℝ)+2)) := by
      field_simp
      ring
    rw [eq] at prod
    constructor
    · simp only [partialConstant, Nat.cast_succ]
      rw [show (n:ℝ) + 1 + 2 = n + 3 by ring,
        show (n:ℝ) + 1 + 1 = n + 2 by ring]
      exact prod
    · exact le_trans (mul_le_of_le_one_right inn f.2) ih.2

/-- The usual twin-prime constant, defined as the limit of the decreasing partial products. -/
noncomputable def twinConstant : ℝ := ⨅ n : ℕ, partialConstant n

theorem twinConstant_bounds : 1/2 ≤ twinConstant ∧ twinConstant ≤ 1 := by
  have h : ∀ n : ℕ, 1/2 ≤ partialConstant n := by
    intro n
    refine le_trans ?_ (partial_bounds n).1
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hb : BddBelow (Set.range partialConstant) := ⟨1/2, by
    rintro _ ⟨n,rfl⟩
    exact h n⟩
  exact ⟨le_ciInf h, (ciInf_le hb 0).trans (partial_bounds 0).2⟩

theorem partialConstant_tendsto : Tendsto partialConstant atTop (nhds twinConstant) := by
  apply tendsto_atTop_ciInf
  · apply antitone_nat_of_succ_le
    intro n
    apply mul_le_of_le_one_right _ (factor_bounds n).2
    exact le_trans (by positivity) (partial_bounds n).1
  · refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact le_trans (by positivity) (partial_bounds n).1
def admissibleClasses (Q : ℕ) : ℕ :=
  ((Finset.range Q).filter fun c => Nat.Coprime (c * (2*c+1)) Q).card
noncomputable def scale {X : ℕ} (v : Window X) (Q : ℕ) : ℝ :=
  (2 * twinConstant / admissibleClasses Q) * ((v.hi - v.lo : ℕ) : ℝ) /
    (Real.log (cap X : ℝ))^2

theorem scale_nonneg {X : ℕ} (v : Window X) (Q : ℕ) : 0 ≤ scale v Q := by
  have h : 0 ≤ twinConstant := le_trans (by norm_num) twinConstant_bounds.1
  unfold scale
  positivity

/-- Additive epsilon on the normalized leading coefficient. These definitions
remain meaningful on any specified sequence of windows. -/
def Lower (B f : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, (c - ε) * B x ≤ f x
def Upper (B f : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, f x ≤ (c + ε) * B x

theorem Lower.weaken {B f : ℕ → ℝ} {c d : ℝ} (h : Lower B f c)
    (hcd : d ≤ c) (hB : ∀ X, 0 ≤ B X) : Lower B f d := by
  intro ε hε
  filter_upwards [h ε hε] with X hx
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hcd ε) (hB X)).trans hx

theorem Upper.weaken {B f : ℕ → ℝ} {c d : ℝ} (h : Upper B f c)
    (hcd : c ≤ d) (hB : ∀ X, 0 ≤ B X) : Upper B f d := by
  intro ε hε
  filter_upwards [h ε hε] with X hx
  exact hx.trans (mul_le_mul_of_nonneg_right (by linarith : c + ε ≤ d + ε) (hB X))

section
variable (v : (X : ℕ) → Window X) (Q c : ℕ)
local notation "T" => fun X => counts (v X) Q c
local notation "B" => fun X => scale (v X) Q

/-- Conditional on the four component estimates in research log §512.
None of the four is introduced as an axiom. -/
theorem lower_from_sieve
    (rough_lower : Lower B (fun X => ((T X).rough : ℝ)) sieveBase)
    (incidence_upper : Upper B (fun X => ((T X).marked : ℝ) / 2) markedLoss)
    (one_upper : Upper B (fun X => ((T X).tripleOne : ℝ) / 2) oneLoss)
    (zero_upper : Upper B (fun X => ((T X).tripleZero : ℝ)) zeroLoss) :
    Lower B (fun X => (T X).W) lowerCoeff := by
  intro ε hε
  have pos : 0 < ε/4 := by positivity
  filter_upwards [rough_lower _ pos, incidence_upper _ pos,
    one_upper _ pos, zero_upper _ pos] with X h₀ h₁ h₂ h₃
  apply le_trans _ (finite_minorant (v X) Q c)
  dsimp only at *
  rw [← lower_arithmetic]
  linarith

/-- The numerical bounds on two of the continuous coefficients can themselves
be supplied by certified integration. The analytic counting estimates are
still required, with their constants in the indicated integral coordinates. -/
theorem lower_from_integral_estimates
    (rough_lower : Lower B (fun X => ((T X).rough : ℝ)) (4 *
      (Real.log (81/19) + ∫ y in (0:ℝ)..1, SieveQuadrature.integrand y)))
    (incidence_upper : Upper B (fun X => ((T X).marked : ℝ) / 2) markedLoss)
    (one_upper : Upper B (fun X => ((T X).tripleOne : ℝ) / 2) oneLoss)
    (zero_upper : Upper B (fun X => ((T X).tripleZero : ℝ))
      (4 * ∫ y in (0:ℝ)..(1/5), Real.log (1+y)/(2+y))) :
    Lower B (fun X => (T X).W) lowerCoeff := by
  refine lower_from_sieve v Q c ?_ incidence_upper one_upper ?_
  · apply rough_lower.weaken _ (fun X => scale_nonneg (v X) Q)
    unfold sieveBase
    linarith only [SieveQuadrature.lowerDelayCoefficient]
  · apply zero_upper.weaken _ (fun X => scale_nonneg (v X) Q)
    unfold zeroLoss
    linarith only [SieveQuadrature.zeroMarkTripleUpper]

/-- Conditional on switching estimates for the two cumulative semiprime counts.
Their exact half-sum supplies the semiprime weights without any independence assumption. -/
theorem upper_from_switching
    (tailA : Upper B (fun X => ((T X).semiA : ℝ)) (4 * Real.log ((181 : ℝ)/19)))
    (tailB : Upper B (fun X => ((T X).semiB : ℝ)) (4 * Real.log ((11 : ℝ)/5))) :
    Upper B (fun X => (T X).Ew) upperCoeff := by
  intro ε hε
  filter_upwards [tailA ε hε, tailB ε hε] with X ha hb
  dsimp only [Counts.Ew, upperCoeff] at *
  linarith

/-- A more detailed sufficient condition for the upper bound. The two
analytic inputs are now about optimized divisor sums and their distribution
errors on integer inputs, before testing those inputs for primality. -/
theorem upper_from_divisor_estimates
    (d : (high : Bool) → (X : ℕ) → SwitchData (switchPool (v X) Q c high))
    (main_est : ∀ high, Upper B (fun X => (d high X).main)
      (4 * Real.log (if high then (11:ℝ)/5 else (181:ℝ)/19)))
    (distribution : ∀ high, Upper B (fun X => (d high X).error) 0) :
    Upper B (fun X => (T X).Ew) upperCoeff := by
  have tail (high : Bool) :
      Upper B (fun X => ((if high then (T X).semiB else (T X).semiA : ℕ) : ℝ))
        (4 * Real.log (if high then (11:ℝ)/5 else (181:ℝ)/19)) := by
    intro ε hε
    have pos : 0 < ε/2 := by positivity
    filter_upwards [main_est high _ pos, distribution high _ pos] with X hm he
    apply (finite_switch_with_error (v X) Q c high (d high X)).trans
    linarith
  exact upper_from_switching v Q c (tail false) (tail true)

theorem eventual_rounded_bounds
    (hl : Lower B (fun X => (T X).W) lowerCoeff)
    (hu : Upper B (fun X => (T X).Ew) upperCoeff) :
    ∀ᶠ X : ℕ in atTop, (38/100 : ℝ) * scale (v X) Q ≤ (T X).W ∧
      (T X).Ew ≤ (608504/100000 : ℝ) * scale (v X) Q := by
  have dl : 0 < lowerCoeff - 38/100 := by norm_num [lowerCoeff]
  have du : 0 < 608504/100000 - upperCoeff := sub_pos.mpr weighted_semiprime_log_upper
  filter_upwards [hl _ dl, hu _ du] with X h₁ h₂
  simpa only [sub_sub_cancel, add_sub_cancel] using And.intro h₁ h₂
end

/-- The hypotheses on the moving interval in §512. -/
def InverseLogWindows (v : (X : ℕ) → Window X) (j : ℕ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ X : ℕ in atTop,
    c₁ * X / (Real.log X)^j ≤ (((v X).hi - (v X).lo : ℕ) : ℝ) ∧
    (((v X).hi - (v X).lo : ℕ) : ℝ) ≤ c₂ * X / (Real.log X)^j

/-- Exact specification of the two unconditional asymptotic theorems requested.
The theorem statements proved above still take the indicated analytic inputs. -/
def AnalyticTarget : Prop :=
  ∀ Q c : ℕ, 0 < Q → 12 ∣ Q → c < Q → Nat.Coprime (c*(2*c+1)) Q →
    ∀ (v : (X : ℕ) → Window X) (j : ℕ), InverseLogWindows v j →
      Lower (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).W) lowerCoeff ∧
      Upper (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).Ew) upperCoeff

def exampleWindow : Window 32 := ⟨32, 64, by decide, by decide, by decide⟩

def dyad (X : ℕ) : Window X := ⟨X, 2*X, le_rfl, by omega, le_rfl⟩

/-- No asymptotic assumptions: on a single window positive surplus detects
exactly the existence of an actual prime pair in the specified progression. -/
theorem surplus_iff {X : ℕ} (v : Window X) (Q c : ℕ) :
    (counts v Q c).Ew < (counts v Q c).W ↔
    ∃ p ∈ Finset.Ioc v.lo v.hi, p.Prime ∧ p % Q = c ∧ (companion p).Prime := by
  rw [Counts.W, lt_add_iff_pos_left, Nat.cast_pos]
  change 0 < ∑ p ∈ rows v Q c, bit ((factors p).length = 1) ↔ _
  rw [Finset.sum_pos_iff_of_nonneg (by intros; omega)]
  constructor
  · rintro ⟨p, hrow, hval⟩
    obtain ⟨hpI, hp, hc, _⟩ := Finset.mem_filter.mp hrow
    refine ⟨p, hpI, hp, hc, singleton_iff_prime.mp ?_⟩
    by_contra hh
    simp [bit, hh] at hval
  · rintro ⟨p, hpI, hp, hc, hD⟩
    exact ⟨p, genuine_mem_rows v Q c hpI hp hc hD,
      by simp [bit, singleton_iff_prime.mpr hD]⟩

/-- The conjecture in the given progression is equivalent to positive surplus
in windows of arbitrarily large lower endpoint. -/
theorem unbounded_surplus_iff (Q c : ℕ) :
    (∀ K : ℕ, ∃ X ≥ K, (counts (dyad X) Q c).Ew < (counts (dyad X) Q c).W) ↔
    ∀ K : ℕ, ∃ p > K, p.Prime ∧ p % Q = c ∧ (companion p).Prime := by
  constructor
  · intro h K
    obtain ⟨X, hX, hw⟩ := h K
    obtain ⟨p, hpI, hp⟩ := (surplus_iff (dyad X) Q c).mp hw
    exact ⟨p, lt_of_le_of_lt hX (Finset.mem_Ioc.mp hpI).1, hp⟩
  · intro h K
    obtain ⟨p, hK, hp, hc, hD⟩ := h (K+1)
    refine ⟨p-1, by omega, (surplus_iff (dyad (p-1)) Q c).mpr ?_⟩
    exact ⟨p, Finset.mem_Ioc.mpr (by simp [dyad]; omega), hp, hc, hD⟩

/-- A genuine finite instance with no Sophie Germain pair. The two
semiprime companions are 95=5·19 and 119=7·17. -/
theorem finite_counts :
    let t := counts exampleWindow 12 11
    t.prime = 0 ∧ t.semiA = 2 ∧ t.semiB = 2 := by
  decide +kernel

private theorem log129_bounds : 3 < Real.log 129 ∧ Real.log 129 < 5 := by
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by simp
  have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by simp
  have hu := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 3
  have hp : (27/10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10) hp 5
  constructor
  · apply (Real.lt_log_iff_exp_lt (by norm_num)).2
    rw [h3]; norm_num at hu; linarith
  · apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    rw [h5]; norm_num at hl; linarith

/-- Both numerical inequalities hold in this specific prime-free interval.
No input from the four asymptotic sieve estimates or switching is used. -/
theorem finite_example :
    lowerCoeff * scale exampleWindow 12 ≤ (counts exampleWindow 12 11).W ∧
    (counts exampleWindow 12 11).Ew ≤ upperCoeff * scale exampleWindow 12 := by
  obtain ⟨hn, ha, hb⟩ := finite_counts
  have hj : admissibleClasses 12 = 2 := by decide +kernel
  have hs : scale exampleWindow 12 = twinConstant * 32 / (Real.log 129)^2 := by
    norm_num [scale, hj, exampleWindow, cap]
  have hu : 4 ≤ upperCoeff := by
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by simp
    have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2
    have hl : 2 < Real.log ((1991:ℝ)/95) := by
      apply (Real.lt_log_iff_exp_lt (by norm_num)).2
      rw [h2]; norm_num at he; linarith
    unfold upperCoeff
    rw [← Real.log_mul (by norm_num : (181:ℝ)/19 ≠ 0) (by norm_num : (11:ℝ)/5 ≠ 0)]
    norm_num at hl ⊢
    linarith
  have hlo := twinConstant_bounds.1
  have hhi := twinConstant_bounds.2
  obtain ⟨hl, hr⟩ := log129_bounds
  have hpos : 0 < (Real.log 129)^2 := sq_pos_of_pos (by linarith)
  have hB₁ : (16:ℝ)/25 ≤ scale exampleWindow 12 := by
    rw [hs, le_div_iff₀ hpos]
    nlinarith [sq_nonneg (Real.log 129), mul_pos (by linarith : 0 < 5-Real.log 129)
      (by linarith : 0 < 5+Real.log 129)]
  have hB₂ : scale exampleWindow 12 ≤ (32:ℝ)/9 := by
    rw [hs, div_le_iff₀ hpos]
    nlinarith [mul_pos (by linarith : 0 < Real.log 129-3)
      (by linarith : 0 < Real.log 129+3)]
  simp only [Counts.W, Counts.Ew, hn, ha, hb, Nat.cast_zero, Nat.cast_ofNat, zero_add]
  constructor
  · unfold lowerCoeff
    linarith
  · calc (2 + 2 : ℝ) / 2 ≤ 4 * (16 / 25) := by norm_num
         _ ≤ _ := mul_le_mul hu hB₁ (by norm_num) (by linarith)
end
end SophieGermain

namespace SophieGermain

/-- Continuous coefficient obtained by counting triples with exactly one marked factor. -/
noncomputable def oneMarkTripleCoefficient : ℝ :=
  (Real.log (11 / 5) * Real.log (905 / 209) +
    ∫ y in (19 / 181 : ℝ)..(5 / 11),
      (Real.log (1 - (5 / 11) * y) - Real.log (1 + y)) / y) / 2

theorem four_oneMarkTripleCoefficient_le :
    4 * oneMarkTripleCoefficient ≤ oneLoss := by
  unfold oneMarkTripleCoefficient oneLoss
  linarith only [SieveTripleIntegrals.oneMarkTripleUpper]

/-- Three of the four component estimates may now be stated with their
integral coefficients. Each hypothesis still concerns an asymptotic count. -/
theorem lower_from_three_integral_estimates
    (v : (X : ℕ) → Window X) (Q c : ℕ)
    (rough_lower : Lower (fun X => scale (v X) Q)
      (fun X => ((counts (v X) Q c).rough : ℝ))
      (4 * (Real.log (81 / 19) + ∫ y in (0 : ℝ)..1, SieveQuadrature.integrand y)))
    (incidence_upper : Upper (fun X => scale (v X) Q)
      (fun X => ((counts (v X) Q c).marked : ℝ) / 2) markedLoss)
    (one_upper : Upper (fun X => scale (v X) Q)
      (fun X => ((counts (v X) Q c).tripleOne : ℝ) / 2) (4 * oneMarkTripleCoefficient))
    (zero_upper : Upper (fun X => scale (v X) Q)
      (fun X => ((counts (v X) Q c).tripleZero : ℝ))
      (4 * ∫ y in (0 : ℝ)..(1 / 5), Real.log (1 + y) / (2 + y))) :
    Lower (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).W) lowerCoeff :=
  lower_from_integral_estimates v Q c rough_lower incidence_upper
    (one_upper.weaken four_oneMarkTripleCoefficient_le (fun X => scale_nonneg (v X) Q))
    zero_upper

open Set MeasureTheory in
/-- The one-mark triple integral in the original ordered-factor coordinate of
the sieve. Substituting `t = y/(1+y)` separates an elementary logarithm. -/
theorem oneMarkTripleCoefficient_eq_original :
    (∫ t in (19 / 200 : ℝ)..(5 / 16),
      Real.log ((1 - t - 5 / 16) / (5 / 16)) / (t * (1 - t))) / 2 =
      oneMarkTripleCoefficient := by
  let a : ℝ := 19 / 181
  let b : ℝ := 5 / 11
  let f : ℝ → ℝ := fun y => y / (1 + y)
  let fp : ℝ → ℝ := fun y => 1 / (1 + y)^2
  let g : ℝ → ℝ := fun t => Real.log ((1 - t - 5 / 16) / (5 / 16)) / (t * (1 - t))
  let h : ℝ → ℝ := fun y => (Real.log (1 - (5 / 11) * y) - Real.log (1 + y)) / y
  have hab : a ≤ b := by norm_num [a, b]
  have hybounds {y : ℝ} (hy : y ∈ uIcc a b) : 0 < y ∧ y ≤ 5/11 := by
    rw [uIcc_of_le hab] at hy
    exact ⟨lt_of_lt_of_le (by norm_num [a]) hy.1, hy.2⟩
  have hd : ∀ y ∈ uIcc a b, HasDerivAt f (fp y) y := by
    intro y hy
    have h₀ := (hybounds hy).1
    have h₁ : 1 + y ≠ 0 := by positivity
    have d := (hasDerivAt_id y).div ((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y)) h₁
    convert d using 1 <;> try rfl
    all_goals try dsimp [f, fp, id]
    all_goals try ring
  have hfp : ContinuousOn fp (uIcc a b) := by
    intro y hy
    have h₀ := (hybounds hy).1
    apply ContinuousAt.continuousWithinAt
    dsimp [fp]
    fun_prop (disch := positivity)
  have hg : ContinuousOn g (f '' uIcc a b) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h₀, h₂⟩ := hybounds hy
    have hfy : 0 < f y := by dsimp [f]; positivity
    have hfmax : f y ≤ 5 / 16 := by
      dsimp [f]; apply (div_le_iff₀ (by positivity)).mpr; linarith
    have hu : 0 < 1 - f y := by linarith
    have hv : 0 < 1 - f y - 5 / 16 := by linarith
    apply ContinuousAt.continuousWithinAt
    dsimp only [g]
    fun_prop (disch := positivity)
  have sub := intervalIntegral.integral_comp_mul_deriv' hd hfp hg
  have hfa : f a = 19 / 200 := by norm_num [f, a]
  have hfb : f b = 5 / 16 := by norm_num [f, b]
  rw [hfa, hfb] at sub
  have heq : (∫ y in a..b, (g ∘ f) y * fp y) =
      ∫ y in a..b, Real.log (11/5) * (1 / y) + h y := by
    apply intervalIntegral.integral_congr
    intro y hy
    obtain ⟨h₀, h₂⟩ := hybounds hy
    have hden : 0 < 1 + y := by positivity
    have h₃ : 0 < 1 - 5 / 11 * y := by linarith
    have hfy : 1 - y / (1 + y) ≠ 0 := by
      rw [show 1 - y / (1 + y) = 1 / (1 + y) by field_simp; ring]
      positivity
    have hratio : (1 - y / (1+y) - 5/16) / (5/16) =
        (11/5 * (1 - 5/11*y)) / (1+y) := by field_simp; ring
    dsimp [Function.comp_def, g, f, fp, h]
    rw [hratio, Real.log_div (by positivity) hden.ne',
      Real.log_mul (by norm_num) h₃.ne']
    field_simp
    ring
  have hic : IntervalIntegrable (fun y : ℝ => Real.log (11/5) * (1 / y)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro y hy
    have h₀ := (hybounds hy).1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hih : IntervalIntegrable h volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro y hy
    obtain ⟨h₀, h₂⟩ := hybounds hy
    have h₃ : 0 < 1 - 5 / 11 * y := by linarith
    apply ContinuousAt.continuousWithinAt
    dsimp [h]
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_add hic hih, intervalIntegral.integral_const_mul,
    integral_one_div_of_pos (by norm_num [a]) (by norm_num [b])] at heq
  rw [show b / a = 905 / 209 by norm_num [a, b]] at heq
  change (∫ t in (19 / 200 : ℝ)..(5 / 16), g t) / 2 = _
  rw [← sub, heq]
  rfl

/-- The exact original one-mark integral, in the factor coordinate `t`, has
the rounded upper bound used in the finite-to-asymptotic deduction. -/
theorem original_oneMarkTripleUpper :
    (∫ t in (19 / 200 : ℝ)..(5 / 16),
      Real.log ((1 - t - 5 / 16) / (5 / 16)) / (t * (1 - t))) / 2 ≤
      338451232478108 / 10^15 := by
  rw [oneMarkTripleCoefficient_eq_original]
  exact SieveTripleIntegrals.oneMarkTripleUpper

end SophieGermain

namespace SophieGermain

/-- All four numerical coefficients may be supplied as explicit continuous
integrals. The prime counting estimates on each moving window are premises. -/
theorem lower_from_four_integral_estimates
    (v : (X : ℕ) → Window X) (Q c : ℕ)
    (rough_lower : Lower (fun X => scale (v X) Q)
      (fun X => ((counts (v X) Q c).rough : ℝ))
      (4 * (Real.log (81 / 19) + ∫ y in (0 : ℝ)..1, SieveQuadrature.integrand y)))
    (incidence_upper : Upper (fun X => scale (v X) Q)
      (fun X => ((counts (v X) Q c).marked : ℝ) / 2)
      (4 * (Real.log (135/19)/2 + ∫ y in (0:ℝ)..1, SieveMarkedIntegral.integrand y)))
    (one_upper : Upper (fun X => scale (v X) Q)
      (fun X => ((counts (v X) Q c).tripleOne : ℝ) / 2) (4 * oneMarkTripleCoefficient))
    (zero_upper : Upper (fun X => scale (v X) Q)
      (fun X => ((counts (v X) Q c).tripleZero : ℝ))
      (4 * ∫ y in (0 : ℝ)..(1 / 5), Real.log (1 + y) / (2 + y))) :
    Lower (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).W) lowerCoeff := by
  refine lower_from_three_integral_estimates v Q c rough_lower
    (incidence_upper.weaken ?_ (fun X => scale_nonneg (v X) Q)) one_upper zero_upper
  unfold markedLoss
  linarith only [SieveMarkedIntegral.markedCoefficientUpper]

end SophieGermain

namespace SophieGermain

/-- Raw semiprime companions, before imposing primality of the input. -/
def rawProducts {X : ℕ} (v : Window X) (high : Bool) : Finset ℕ :=
  (Finset.Ioc (2*v.lo+1) (2*v.hi+1)).filter fun n =>
    n % 2 = 1 ∧ n.primeFactorsList.Nodup ∧
    (∀ r ∈ n.primeFactorsList, (cap X)^19 ≤ r^200) ∧ n.primeFactorsList.length = 2 ∧
    (high = true → (n.primeFactorsList.filter (fun r => decide (r^16 < (cap X)^5))).length = 0)

/-- The finite source for an upper-sieve divisor pair is exactly a count of
semiprimes in a single reduced residue class of the doubled interval. -/
theorem switched_divisor_progression {X Q c m : ℕ} (v : Window X) (high : Bool)
    (hQ : 0 < Q) (hm : 0 < m) (hc : c < Q) (hdis : Q.Coprime m)
    (hadm : (2*c+1).Coprime Q) :
    ∃ a < 2*(Q*m), a.Coprime (2*(Q*m)) ∧
      ((switchPool v Q c high).filter (fun p => m ∣ p)).card =
      ((rawProducts v high).filter (fun n => n ≡ a [MOD 2*(Q*m)])).card := by
  obtain ⟨a, ha, hred, heq⟩ := SGSwitchClass.reduced_progression hQ hm hdis hadm
  refine ⟨a, ha, hred, Finset.card_bij' (fun p _ => 2*p+1) (fun n _ => (n-1)/2) ?_ ?_ ?_ ?_⟩
  · intro p hp
    simp only [switchPool, Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨⟨hlo,hhi⟩,hclass,hs,hr,hlen,hmarks⟩,hdiv⟩ := hp
    have hpQ : p ≡ c [MOD Q] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hc] using hclass
    simp only [rawProducts, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨⟨by omega,by omega⟩,by omega,hs,hr,hlen,hmarks⟩,(heq p).mp ⟨hpQ,hdiv⟩⟩
  · intro n hn
    simp only [rawProducts, Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨⟨hlo,hhi⟩,hodd,hs,hr,hlen,hmarks⟩,hclass⟩ := hn
    let p := (n-1)/2
    have hid : 2*p+1 = n := by dsimp [p]; omega
    rw [← hid] at hclass
    obtain ⟨hpQ,hm'⟩ := (heq p).mpr hclass
    have hpQ' : p % Q = c := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hc] using hpQ
    change p ∈ _
    simp only [switchPool, Finset.mem_filter, Finset.mem_Ioc, factors, marks, companion, hid]
    exact ⟨⟨⟨by omega,by omega⟩,hpQ',hs,hr,hlen,by simpa only [marks, factors, companion, hid] using hmarks⟩,hm'⟩
  · intro p _; omega
  · intro n hn
    have hodd := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.1
    omega

end SophieGermain

namespace SGMarkedChange

open MeasureTheory
noncomputable section

def base (t : ℝ) := 1 / (4*t*(1/2-t))
def density (s : ℝ) := Real.log (s-2)/(s-1)
def Fzero (s : ℝ) := 1 + ∫ u in (3:ℝ)..max 3 s, density u
def k (y : ℝ) := 12/(31-12*y) * Real.log ((43-24*y)/19)
def ell (y : ℝ) := (Real.log (19+24*y) - Real.log (81-24*y)
  - Real.log 19 + Real.log 81)/2
def dell (y : ℝ) := 12/(19+24*y) + 12/(81-24*y)
def tail (y : ℝ) := ∫ v in y..1, k v
def correction (y : ℝ) := 6/(31-12*y) * Real.log ((43-24*y)/19) *
  Real.log (81*(19+24*y)/(19*(81-24*y)))

private theorem kcont {y : ℝ} (h : y ∈ Set.Icc (0:ℝ) 1) : ContinuousAt k y := by
  have h₁ : 31-12*y ≠ 0 := by linarith [h.2]
  have h₂ : (43-24*y)/19 ≠ 0 := by linarith [h.2]
  unfold k
  fun_prop (disch := assumption)

private theorem tail_deriv {y : ℝ} (h : y ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt tail (-k y) y := by
  apply intervalIntegral.integral_hasDerivAt_left
  · apply ContinuousOn.intervalIntegrable_of_Icc h.2
    intro v hv
    exact (kcont ⟨h.1.trans hv.1, hv.2⟩).continuousWithinAt
  · exact (show Measurable k by unfold k; fun_prop).aestronglyMeasurable.stronglyMeasurableAtFilter
  · exact kcont h

private theorem ell_deriv {y : ℝ} (h : y ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt ell (dell y) y := by
  have hp : 19+24*y ≠ 0 := by linarith [h.1]
  have hq : 81-24*y ≠ 0 := by linarith [h.2]
  have a := (((hasDerivAt_id y).const_mul 24).const_add 19).log hp
  have b := (((hasDerivAt_id y).const_mul 24).const_sub 81).log hq
  convert! (((a.sub b).sub_const (Real.log 19)).add_const (Real.log 81)).div_const 2 using 1
  unfold dell
  simp
  ring

private theorem dell_cont {y : ℝ} (h : y ∈ Set.Icc (0:ℝ) 1) : ContinuousAt dell y := by
  have hp : 19+24*y ≠ 0 := by linarith [h.1]
  have hq : 81-24*y ≠ 0 := by linarith [h.2]
  unfold dell
  fun_prop (disch := assumption)

theorem integrate_by_parts :
    (∫ y in (0:ℝ)..1, dell y * tail y) = ∫ y in (0:ℝ)..1, correction y := by
  have i : Set.uIcc (0:ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le (by norm_num)
  have d1 : IntervalIntegrable (fun y => -k y) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (fun y hy => (kcont hy).neg.continuousWithinAt)
  have d2 : IntervalIntegrable dell volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (fun y hy => (dell_cont hy).continuousWithinAt)
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y hy => ell_deriv (i ▸ hy)) (fun y hy => tail_deriv (i ▸ hy)) d2 d1
  have e0 : ell 0 = 0 := by unfold ell; norm_num
  have t1 : tail 1 = 0 := by simp [tail]
  simp only [e0, t1, mul_zero, zero_mul, sub_zero, zero_sub] at ibp
  have eq : (∫ y in (0:ℝ)..1, ell y * (-k y)) =
      -(∫ y in (0:ℝ)..1, correction y) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [i] at hy
    have hp : 19+24*y ≠ 0 := by linarith [hy.1]
    have hq : 81-24*y ≠ 0 := by linarith [hy.2]
    dsimp only [ell,k,correction]
    rw [Real.log_div (mul_ne_zero (by norm_num : (81:ℝ)≠0) hp) (mul_ne_zero (by norm_num : (19:ℝ)≠0) hq),
      Real.log_mul (by norm_num : (81:ℝ)≠0) hp, Real.log_mul (by norm_num : (19:ℝ)≠0) hq]
    ring
  linarith only [eq, ibp]

theorem inner_substitution (y : ℝ) :
    (∫ u in (3:ℝ)..(81-24*y)/19, density u) = tail y := by
  let c : ℝ := -(24/19)
  let d : ℝ := 81/19
  have h := intervalIntegral.smul_integral_comp_mul_add (a:=y) (b:=(1:ℝ)) density c d
  have h0 : c*1+d=3 := by norm_num [c,d]
  have hy : c*y+d=(81-24*y)/19 := by dsimp [c,d]; ring
  rw [h0, hy, smul_eq_mul, intervalIntegral.integral_symm 3 ((81-24*y)/19)] at h
  unfold tail
  rw [← intervalIntegral.integral_const_mul] at h
  calc
    _ = -(∫ v in y..1, c * density (c*v+d)) := by linarith only [h]
    _ = _ := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only [c,d,density,k]
      have a : -(24/19:ℝ)*v+81/19-2=(43-24*v)/19 := by ring
      have b : -(24/19:ℝ)*v+81/19-1=(2/19)*(31-12*v) := by ring
      rw [a,b]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

private theorem fcont (s : ℝ) : ContinuousAt Fzero s := by
  let z : ℝ := max 3 s
  have hz : 3 ≤ z := le_max_left .. 
  have dc {u : ℝ} (h : 3 ≤ u) : ContinuousAt density u := by
    have h₁ : u-2 ≠ 0 := by linarith
    have h₂ : u-1 ≠ 0 := by linarith
    unfold density
    fun_prop (disch := assumption)
  have d : IntervalIntegrable density volume 3 z :=
    ContinuousOn.intervalIntegrable_of_Icc hz (fun u hu => (dc hu.1).continuousWithinAt)
  have deriv := intervalIntegral.integral_hasDerivAt_right d
    (show Measurable density by unfold density; fun_prop).aestronglyMeasurable.stronglyMeasurableAtFilter
    (dc hz)
  exact continuousAt_const.add (deriv.continuousAt.comp (continuousAt_const.max continuousAt_id))

def argument (t : ℝ) := (1/2 - t)/(19/200)
def extra (t : ℝ) := base t * (Fzero (argument t) - 1)

private theorem bcont {t : ℝ} (hp : 0 < t) (hq : t < 1/2) : ContinuousAt base t := by
  have hn : 4*t*(1/2-t) ≠ 0 := by positivity
  unfold base
  fun_prop (disch := assumption)

private theorem xcont {t : ℝ} (hp : 0 < t) (hq : t < 1/2) : ContinuousAt extra t := by
  exact (bcont hp hq).mul (((fcont _).comp (show ContinuousAt argument t by unfold argument; fun_prop)).sub continuousAt_const)

theorem base_integral :
    (∫ t in (19/200 : ℝ)..(5/16), base t) = Real.log (135/19) / 2 := by
  let P (t : ℝ) := (Real.log t - Real.log (1/2-t))/2
  have si : Set.uIcc (19/200:ℝ) (5/16) = Set.Icc (19/200) (5/16) := Set.uIcc_of_le (by norm_num)
  have hd : ∀ y ∈ Set.uIcc (19/200:ℝ) (5/16), HasDerivAt P (base y) y := by
    intro y hy
    rw [si] at hy
    have hp : y ≠ 0 := by linarith [hy.1]
    have hq : 1/2-y ≠ 0 := by linarith [hy.2]
    convert! ((Real.hasDerivAt_log hp).sub (((hasDerivAt_id y).const_sub (1/2)).log hq)).div_const 2 using 1
    dsimp [base]
    field_simp
    ring_nf
    field_simp [show (1-y*2) ≠ 0 by linarith [hy.2]]
    ring
  have bc : IntervalIntegrable base volume (19/200) (5/16) :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (fun y hy => (bcont (by linarith [hy.1]) (by linarith [hy.2])).continuousWithinAt)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd bc]
  dsimp [P]
  rw [← Real.log_div (by norm_num : (5/16:ℝ)≠0) (by norm_num),
      ← Real.log_div (by norm_num : (19/200:ℝ)≠0) (by norm_num),
      ← sub_div, ← Real.log_div (by norm_num) (by norm_num)]
  norm_num

theorem extra_left :
    (∫ t in (19/200:ℝ)..(43/200), extra t) = ∫ y in (0:ℝ)..1, dell y * tail y := by
  have s := intervalIntegral.smul_integral_comp_mul_add (a:=(0:ℝ)) (b:=(1:ℝ))
    extra (3/25) (19/200)
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul] at s
  rw [show (3/25:ℝ)*0 + 19/200 = 19/200 by norm_num,
      show (3/25:ℝ)*1 + 19/200 = 43/200 by norm_num] at s
  rw [← s]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (by norm_num)] at hy
  have arg : argument ((3/25)*y+19/200) = (81-24*y)/19 := by unfold argument; ring
  have hge : 3 ≤ (81-24*y)/19 := by linarith [hy.2]
  dsimp only [extra,Fzero]
  rw [arg,max_eq_right hge,inner_substitution,add_sub_cancel_left]
  have lhs : 3/25*base (3/25*y+19/200) = dell y := by
    unfold base dell
    have hp : 19+24*y ≠ 0 := by linarith [hy.1]
    have hq : 81-24*y ≠ 0 := by linarith [hy.2]
    have h₁ : (3/25)*y+19/200 = (19+24*y)/200 := by ring
    have h₂ : (1/2:ℝ)-(19+24*y)/200 = (81-24*y)/200 := by ring
    rw [h₁,h₂]
    field_simp
    ring
  linarith only [congrArg (· * tail y) lhs]

/-- The marked integral in its original factor-exponent variable equals
the expression to which the rational polynomial majorant is applied. -/
theorem original_marked :
    (∫ t in (19/200:ℝ)..(5/16), Fzero ((1/2-t)/(19/200))/(4*t*(1/2-t))) =
    Real.log (135/19)/2 + ∫ y in (0:ℝ)..1, correction y := by
  have xb {a b : ℝ} (ha : 0 < a) (hb : b < 1/2) (hab : a ≤ b) :
      IntervalIntegrable extra volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (fun v h =>
      (xcont (ha.trans_le h.1) (h.2.trans_lt hb)).continuousWithinAt)
  have bint : IntervalIntegrable base volume (19/200) (5/16) :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (fun y hy => (bcont (by linarith [hy.1]) (by linarith [hy.2])).continuousWithinAt)
  have right : (∫ t in (43/200:ℝ)..(5/16), extra t) = 0 := by
    calc
      _ = ∫ t in (43/200:ℝ)..(5/16), (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        have hle : argument t ≤ 3 := by unfold argument; linarith [ht.1]
        simp [extra,Fzero,max_eq_left hle]
      _ = 0 := by simp
  have split := intervalIntegral.integral_add_adjacent_intervals
    (xb (a:=19/200) (b:=43/200) (by norm_num) (by norm_num) (by norm_num))
    (xb (a:=43/200) (b:=5/16) (by norm_num) (by norm_num) (by norm_num))
  calc
    _ = ∫ t in (19/200:ℝ)..(5/16), base t + extra t := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [base,extra,argument]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add bint (xb (by norm_num) (by norm_num) (by norm_num)),
        base_integral, ← split, right, add_zero, extra_left, integrate_by_parts]

end
end SGMarkedChange

namespace SophieGermain

open Set in
/-- The ordered triple with no marked factor has smallest exponent from
5/16 to 1/3. The substitution `t = 1/(3+y)` reverses the two endpoints. -/
theorem zeroMarkTripleCoefficient_eq_transformed :
    (∫ t in (5 / 16 : ℝ)..(1 / 3),
      Real.log ((1 - t - t) / t) / (t * (1 - t))) =
      ∫ y in (0 : ℝ)..(1 / 5), Real.log (1 + y) / (2 + y) := by
  let f : ℝ → ℝ := fun y => 1 / (3 + y)
  let fp : ℝ → ℝ := fun y => -(1 / (3 + y)^2)
  let g : ℝ → ℝ := fun t => Real.log ((1 - t - t) / t) / (t * (1 - t))
  have hybounds {y : ℝ} (hy : y ∈ uIcc (0:ℝ) (1/5)) : 0 ≤ y ∧ y ≤ 1/5 := by
    rwa [uIcc_of_le (by norm_num)] at hy
  have hd : ∀ y ∈ uIcc (0:ℝ) (1/5), HasDerivAt f (fp y) y := by
    intro y hy
    have h₀ := (hybounds hy).1
    have hden : 3 + y ≠ 0 := by positivity
    have d := (hasDerivAt_const y (1:ℝ)).div
      ((hasDerivAt_const y (3:ℝ)).add (hasDerivAt_id y)) hden
    convert d using 1 <;> try rfl
    all_goals try dsimp [f, fp, id]
    all_goals try ring
  have hfp : ContinuousOn fp (uIcc (0:ℝ) (1/5)) := by
    intro y hy
    have h₀ := (hybounds hy).1
    apply ContinuousAt.continuousWithinAt
    dsimp [fp]
    fun_prop (disch := positivity)
  have hg : ContinuousOn g (f '' uIcc (0:ℝ) (1/5)) := by
    rintro _ ⟨y, hy, rfl⟩
    have h₀ := (hybounds hy).1
    have hfy : 0 < f y := by dsimp [f]; positivity
    have hfmax : f y ≤ 1 / 3 := by
      dsimp [f]; apply (div_le_iff₀ (by positivity)).mpr; linarith
    have hu : 0 < 1 - f y := by linarith
    have hv : 0 < 1 - f y - f y := by linarith
    apply ContinuousAt.continuousWithinAt
    dsimp only [g]
    fun_prop (disch := positivity)
  have sub := intervalIntegral.integral_comp_mul_deriv' hd hfp hg
  have hfa : f 0 = 1 / 3 := by norm_num [f]
  have hfb : f (1/5) = 5 / 16 := by norm_num [f]
  rw [hfa, hfb] at sub
  have heq : (∫ y in (0 : ℝ)..(1 / 5), (g ∘ f) y * fp y) =
      ∫ y in (0 : ℝ)..(1 / 5), -(Real.log (1 + y) / (2 + y)) := by
    apply intervalIntegral.integral_congr
    intro y hy
    have h₀ := (hybounds hy).1
    have hden : 0 < 3 + y := by positivity
    have hnum : 0 < 2 + y := by positivity
    have hratio : (1 - 1 / (3+y) - 1 / (3+y)) / (1 / (3+y)) = 1+y := by
      field_simp
      ring
    dsimp [Function.comp_def, g, f, fp]
    rw [hratio, show 1 - 1 / (3 + y) = (2 + y)/(3 + y) by field_simp; ring]
    field_simp [hden.ne', hnum.ne']
  rw [intervalIntegral.integral_neg] at heq
  change (∫ t in (5 / 16 : ℝ)..(1 / 3), g t) = _
  rw [intervalIntegral.integral_symm, ← sub, heq, neg_neg]

theorem original_zeroMarkTripleUpper :
    (∫ t in (5 / 16 : ℝ)..(1 / 3),
      Real.log ((1 - t - t) / t) / (t * (1 - t))) ≤ 8818814604406 / 10^15 := by
  rw [zeroMarkTripleCoefficient_eq_transformed]
  exact SieveQuadrature.zeroMarkTripleUpper

end SophieGermain

namespace SophieGermain

/-- Integration and rounding for all four components in the exponent
coordinates of the sieve. The three losses are the marked incidence,
one-mark triple and zero-mark triple terms, respectively. -/
theorem lower_from_exponent_integrals
    (v : (X : ℕ) → Window X) (Q c : ℕ)
    (rough_lower : Lower (fun X => scale (v X) Q)
      (fun X => ((counts (v X) Q c).rough : ℝ))
      (4 * (Real.log (81/19) + ∫ u in (2:ℝ)..(62/19),
        Real.log (u-1)/u * Real.log ((81/19)/(1+u)))))
    (incidence_upper : Upper (fun X => scale (v X) Q)
      (fun X => ((counts (v X) Q c).marked : ℝ) / 2)
      (4 * ∫ t in (19/200:ℝ)..(5/16), SGMarkedChange.Fzero ((1/2-t)/(19/200))/(4*t*(1/2-t))))
    (one_upper : Upper (fun X => scale (v X) Q)
      (fun X => ((counts (v X) Q c).tripleOne : ℝ) / 2)
      (4 * ((∫ t in (19/200:ℝ)..(5/16), Real.log ((1-t-5/16)/(5/16))/(t*(1-t)))/2)))
    (zero_upper : Upper (fun X => scale (v X) Q)
      (fun X => ((counts (v X) Q c).tripleZero : ℝ))
      (4 * ∫ t in (5/16:ℝ)..(1/3), Real.log ((1-t-t)/t)/(t*(1-t)))) :
    Lower (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).W) lowerCoeff := by
  have hB := fun X => scale_nonneg (v X) Q
  apply lower_from_sieve v Q c (rough_lower.weaken ?_ hB) (incidence_upper.weaken ?_ hB)
      (one_upper.weaken ?_ hB) (zero_upper.weaken ?_ hB)
  · unfold sieveBase
    linarith only [SieveQuadrature.lowerDelayOriginal]
  · rw [SGMarkedChange.original_marked]
    change 4 * (Real.log (135/19)/2 + ∫ y in (0:ℝ)..1, SieveMarkedIntegral.integrand y) ≤ _
    unfold markedLoss
    linarith only [SieveMarkedIntegral.markedCoefficientUpper]
  · unfold oneLoss
    linarith only [original_oneMarkTripleUpper]
  · unfold zeroLoss
    linarith only [original_zeroMarkTripleUpper]

end SophieGermain

/-! Absolute convergence of the harmonic correction to the upper Selberg sieve.
Prime factors of the fixed modulus are treated as a finite exceptional set. -/

namespace SGUpperLocal

open Finset
open scoped BigOperators

/-- A positive multiplicative series is summable if the excess over one of each
of its local factors has a summable majorant. -/
theorem summable_from_local {f u : ℕ → ℝ} (f0 : f 0 = 0) (f1 : f 1 = 1)
    (fpos : ∀ n, 0 ≤ f n)
    (fmul : ∀ {m n}, m.Coprime n → f (m*n) = f m * f n)
    (upos : ∀ p, 0 ≤ u p) (usum : Summable u)
    (localSum : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => ‖f (p^k)‖))
    (localBound : ∀ {p : ℕ}, p.Prime → (∑' k : ℕ, f (p^k)) ≤ 1 + u p) :
    Summable f := by
  classical
  apply summable_of_sum_range_le (c := Real.exp (∑' n, u n)) fpos
  intro N
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    f1 fmul localSum N).2
  have hi := hasSum_subtype_iff_indicator.mp h
  calc
    _ = ∑ n ∈ range N, (N.smoothNumbers.indicator f) n := by
      apply sum_congr rfl
      intro n hn
      rcases n.eq_zero_or_pos with rfl | hn0
      · simp [Set.indicator, f0, ite_self]
      · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hn0 (mem_range.mp hn))]
    _ ≤ ∏ p ∈ N.primesBelow, ∑' k : ℕ, f (p^k) := by
      rw [← hi.tsum_eq]
      exact hi.summable.sum_le_tsum _ fun n _ => Set.indicator_nonneg (fun k _ => fpos k) _
    _ ≤ ∏ p ∈ N.primesBelow, (1 + u p) :=
      prod_le_prod (fun _ _ => tsum_nonneg fun _ => fpos _)
        (fun _ hp => localBound (Nat.prime_of_mem_primesBelow hp))
    _ ≤ Real.exp (∑ p ∈ N.primesBelow, u p) := Real.prod_one_add_le_exp_sum _ upos
    _ ≤ _ := Real.exp_le_exp.mpr (usum.sum_le_tsum _ fun n _ => upos n)

/-- The coefficients of the local harmonic correction after removing the
geometric series at a prime. Index zero is the constant term. -/
noncomputable def correction (bad : Finset ℕ) (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => if p ∈ bad then -1 / p else 2 / ((p : ℝ) * (p - 2))
  | 2 => if p ∈ bad then 0 else -1 / ((p : ℝ) * (p - 2))
  | _ + 3 => 0

private noncomputable def envelope (bad : Finset ℕ) (p : ℕ) : ℝ :=
  (if p ∈ bad then 1 else 0) + 9 * (p : ℝ) ^ (-(3/2 : ℝ))

private theorem envelope_summable (bad : Finset ℕ) : Summable (envelope bad) := by
  apply Summable.add
  · exact summable_of_ne_finset_zero fun p (hp : p ∉ bad) => if_neg hp
  · exact (Real.summable_nat_rpow.mpr (by norm_num : -(3/2 : ℝ) < -1)).mul_left 9

private theorem local_envelope (bad : Finset ℕ) (two : 2 ∈ bad) {p : ℕ} (hp : p.Prime) :
    |correction bad p 1| * (p : ℝ) ^ (1/4 : ℝ) +
    |correction bad p 2| * (p : ℝ) ^ (1/2 : ℝ) ≤ envelope bad p := by
  have hx : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hx1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have he : 0 ≤ 9 * (p : ℝ) ^ (-(3/2 : ℝ)) := by positivity
  by_cases hb : p ∈ bad
  · simp only [correction, hb, if_true, abs_div, abs_neg, abs_one, abs_of_pos hx,
      abs_zero, zero_mul, add_zero, envelope]
    have h := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/4 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h
    calc
      _ ≤ 1 / (p : ℝ) * p := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 := by field_simp
      _ ≤ _ := by linarith
  · have hp3n : 3 ≤ p := by
      have hne : p ≠ 2 := fun h => hb (h ▸ two)
      have := hp.two_le
      omega
    have hp3 : 3 ≤ (p : ℝ) := by exact_mod_cast hp3n
    have hd : 0 < (p : ℝ) * (p - 2) := mul_pos hx (by linarith)
    simp only [correction, hb, if_false, envelope, zero_add, abs_div, abs_neg, abs_one,
      abs_of_pos hd, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hq := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/4 : ℝ) ≤ 1/2)
    have hi : (p : ℝ) ^ (-(3/2 : ℝ)) = (p : ℝ) ^ (1/2 : ℝ) / (p : ℝ)^2 := by
      rw [show -(3/2 : ℝ) = 1/2 - 2 by norm_num, Real.rpow_sub hx, Real.rpow_two]
    rw [hi]
    calc
      _ ≤ 2 / ((p : ℝ) * (p - 2)) * (p : ℝ) ^ (1/2 : ℝ) +
          1 / ((p : ℝ) * (p - 2)) * (p : ℝ) ^ (1/2 : ℝ) := by gcongr
      _ = (3 / ((p : ℝ) * (p - 2))) * (p : ℝ) ^ (1/2 : ℝ) := by ring
      _ ≤ (9 / (p : ℝ)^2) * (p : ℝ) ^ (1/2 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx.le _)
        apply (div_le_div_iff₀ hd (sq_pos_of_pos hx)).2
        nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hp3)]
      _ = _ := by ring

/-- The first quarter-power moment of the multiplicative correction converges.
The finite exceptional set must contain two. -/
theorem correction_quarter_summable (bad : Finset ℕ) (two : 2 ∈ bad)
    (h : ArithmeticFunction ℝ) (hm : h.IsMultiplicative)
    (hpowers : ∀ {p : ℕ}, p.Prime → ∀ k, h (p^k) = correction bad p k) :
    Summable (fun n : ℕ => |h n| * (n : ℝ) ^ (1/4 : ℝ)) := by
  let f := fun n : ℕ => |h n| * (n : ℝ) ^ (1/4 : ℝ)
  have fpos (n : ℕ) : 0 ≤ f n := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg n.cast_nonneg _)
  have fsupp {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ∉ range 3) : f (p^k) = 0 := by
    have hk3 : 3 ≤ k := Nat.le_of_not_gt (fun hh => hk (mem_range.mpr hh))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk3
    simp [f, hpowers hp, Nat.add_comm 3 j, correction]
  change Summable f
  apply summable_from_local (f := f) (u := envelope bad)
  · simp [f]
  · simp [f, hm.1]
  · exact fpos
  · intro m n hc
    simp only [f, hm.map_mul_of_coprime hc, abs_mul, Nat.cast_mul,
      Real.mul_rpow m.cast_nonneg n.cast_nonneg]
    ring
  · intro n
    unfold envelope
    split_ifs <;> positivity
  · exact envelope_summable bad
  · intro p hp
    exact summable_of_ne_finset_zero (s := range 3) fun k hk => by simp [fsupp hp hk]
  · intro p hp
    rw [tsum_eq_sum (s := range 3) (fun _ hk => fsupp hp hk)]
    have eval2 : ((p : ℝ)^2) ^ (1/4 : ℝ) = (p : ℝ) ^ (1/2 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul p.cast_nonneg]
      norm_num
    have he1 : h p = correction bad p 1 := by simpa only [pow_one] using hpowers hp 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, f, pow_zero,
      pow_one, hm.1, abs_one, Real.one_rpow, one_mul, he1, hpowers hp 2,
      Nat.cast_pow, eval2, add_assoc]
    exact add_le_add_right (local_envelope bad two hp) 1

/-- This supplies the logarithmically weighted absolute summability hypothesis
of the harmonic convolution estimate for any multiplicative correction having
these local factors. -/
theorem correction_log_summable (bad : Finset ℕ) (two : 2 ∈ bad)
    (h : ArithmeticFunction ℝ) (hm : h.IsMultiplicative)
    (hpowers : ∀ {p : ℕ}, p.Prime → ∀ k, h (p^k) = correction bad p k) :
    Summable (fun n : ℕ => |h n| * Real.log (2 * (n : ℝ))) := by
  have s := (correction_quarter_summable bad two h hm hpowers).mul_left
    (4 * (2 : ℝ) ^ (1/4 : ℝ))
  apply Summable.of_nonneg_of_le _ _ s
  · intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact mul_nonneg (abs_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*n by omega)))
  · intro n
    have hl := Real.log_le_rpow_div (x := 2 * (n : ℝ)) (by positivity)
      (by norm_num : (0 : ℝ) < 1/4)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) n.cast_nonneg] at hl
    exact (mul_le_mul_of_nonneg_left hl (abs_nonneg (h n))).trans_eq (by ring)

/-- The actual multiplicative function specified by the local corrections. -/
noncomputable def harmonicCorrection (bad : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod (correction bad), by simp⟩

theorem harmonicCorrection_multiplicative (bad : Finset ℕ) :
    (harmonicCorrection bad).IsMultiplicative := by
  constructor
  · simp [harmonicCorrection]
  · intro m n hc
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    change (if m*n = 0 then 0 else (m*n).factorization.prod (correction bad)) =
      (if m = 0 then 0 else m.factorization.prod (correction bad)) *
      (if n = 0 then 0 else n.factorization.prod (correction bad))
    rw [if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn,
      Nat.factorization_mul_of_coprime hc, Finsupp.prod_add_index_of_disjoint]
    exact hc.disjoint_primeFactors

theorem harmonicCorrection_prime_pow (bad : Finset ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    harmonicCorrection bad (p^k) = correction bad p k := by
  change (if p^k = 0 then 0 else (p^k).factorization.prod (correction bad)) = _
  rw [if_neg (pow_ne_zero _ hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index]
  rfl

theorem selberg_correction_summable (bad : Finset ℕ) (two : 2 ∈ bad) :
    Summable (fun n : ℕ => |harmonicCorrection bad n| * Real.log (2 * (n : ℝ))) :=
  correction_log_summable bad two _ (harmonicCorrection_multiplicative bad)
    (harmonicCorrection_prime_pow bad)

/-- The residue of the harmonic summatory term is the product of
`(p-1)^2/(p(p-2))` at the ordinary primes and `1-1/p` at the exceptional primes. -/
theorem selberg_correction_product (bad : Finset ℕ) (two : 2 ∈ bad) :
    HasProd (fun q : Nat.Primes =>
      let p : ℝ := (q.val : ℝ)
      if q.val ∈ bad then 1 - 1/p else (p-1)^2/(p*(p-2)))
      (∑' n : ℕ, harmonicCorrection bad n) := by
  have s := correction_quarter_summable bad two _ (harmonicCorrection_multiplicative bad)
    (harmonicCorrection_prime_pow bad)
  have sa : Summable (fun n : ℕ => ‖harmonicCorrection bad n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ s
    intro n
    rw [Real.norm_eq_abs]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow
        (by exact_mod_cast (show 1 ≤ n from hn)) (by norm_num))
  apply ((harmonicCorrection_multiplicative bad).eulerProduct_hasProd sa).congr_fun
  intro q
  have hp := q.property
  rw [tsum_eq_sum (s := range 3) (fun k (hk : k ∉ range 3) => by
    have hk3 : 3 ≤ k := Nat.le_of_not_gt (fun hh => hk (mem_range.mpr hh))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk3
    rw [harmonicCorrection_prime_pow bad hp, Nat.add_comm 3 j]
    rfl)]
  simp only [sum_range_succ, sum_range_zero, zero_add, harmonicCorrection_prime_pow bad hp,
    correction]
  by_cases hb : q.val ∈ bad
  · simp [hb]
    ring
  · have hx : (q.val : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hn : q.val ≠ 2 := fun he => hb (he ▸ two)
    have hd : (q.val : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
    simp only [hb, if_false]
    field_simp
    ring

/-- The normalized logarithmic convolution with the reciprocal weights. -/
noncomputable def invNat : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩

theorem invNat_multiplicative : invNat.IsMultiplicative := by
  constructor
  · simp [invNat]
  · intro m n _
    change ((m*n : ℕ) : ℝ)⁻¹ = (m : ℝ)⁻¹ * (n : ℝ)⁻¹
    rw [Nat.cast_mul, mul_inv]

private theorem scaled_convolution (h : ArithmeticFunction ℝ) (n : ℕ) :
    (n : ℝ) * (h * invNat) n = ∑ d ∈ n.divisors, h d * (d : ℝ) := by
  rw [ArithmeticFunction.mul_apply, Finset.mul_sum,
    Nat.sum_divisorsAntidiagonal (fun i j => (n:ℝ) * (h i * invNat j))]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hdn, hn⟩ := Nat.mem_divisors.mp hd
  have hmul := Nat.div_mul_cancel hdn
  have hc : ((n / d : ℕ) : ℝ) * (d : ℝ) = n := by exact_mod_cast hmul
  have hdv : ((n / d : ℕ) : ℝ) ≠ 0 := by
    have hnz : (n/d)*d ≠ 0 := by rwa [hmul]
    exact_mod_cast (left_ne_zero_of_mul hnz)
  change (n : ℝ) * (h d * ((n/d : ℕ) : ℝ)⁻¹) = _
  rw [← hc]
  field_simp

private theorem prime_sum_stable (bad : Finset ℕ) (p k : ℕ) :
    (∑ j ∈ range (k+3), correction bad p j * (p : ℝ)^j) =
      ∑ j ∈ range 3, correction bad p j * (p : ℝ)^j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 + 3 = (k+3)+1 by omega, sum_range_succ, ih]
    simp [correction]

/-- Convolution recovers the standard Selberg divisor weight at every prime power.
It is supported on squarefree numbers coprime to the exceptional primes. -/
theorem selberg_weight_prime_pow (bad : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (two : 2 ∈ bad) (k : ℕ) :
    (harmonicCorrection bad * invNat) (p^k) =
      if k = 0 then 1 else if k = 1 ∧ p ∉ bad then 1 / ((p : ℝ)-2) else 0 := by
  have sc := scaled_convolution (harmonicCorrection bad) (p^k)
  rw [Nat.sum_divisors_prime_pow hp, Nat.cast_pow] at sc
  simp only [harmonicCorrection_prime_pow bad hp, Nat.cast_pow] at sc
  have hpos : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases k with _ | k
  · simpa [correction] using sc
  rcases k with _ | k
  · simp only [pow_one, sum_range_succ, sum_range_zero, zero_add, pow_zero,
      correction, one_mul] at sc
    by_cases hb : p ∈ bad
    · simp [hb] at sc ⊢
      apply mul_left_cancel₀ hpos
      rw [mul_zero, sc]
      field_simp
      ring
    · have hne : p ≠ 2 := fun he => hb (he ▸ two)
      have hd : (p : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
      simp [hb] at sc ⊢
      apply mul_left_cancel₀ hpos
      rw [sc]
      field_simp
      ring
  · rw [prime_sum_stable] at sc
    have powpos : (p : ℝ) ^ (k+2) ≠ 0 := pow_ne_zero _ hpos
    have rhs : (∑ j ∈ range 3, correction bad p j * (p : ℝ)^j) = 0 := by
      simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one,
        correction, one_mul]
      by_cases hb : p ∈ bad
      · simp [hb, hpos]
      · have hne : p ≠ 2 := fun he => hb (he ▸ two)
        have hd : (p : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
        simp only [hb, if_false]
        field_simp
        ring
    rw [rhs] at sc
    simpa using (mul_eq_zero.mp sc).resolve_left powpos

/-- On positive integers the convolution is the product of the squarefree
Selberg divisor weights at the good prime factors. -/
theorem selberg_weight_factorization (bad : Finset ℕ) (two : 2 ∈ bad)
    {n : ℕ} (hn : n ≠ 0) :
    (harmonicCorrection bad * invNat) n = n.factorization.prod (fun p k =>
      if k = 1 ∧ p ∉ bad then 1 / ((p : ℝ)-2) else 0) := by
  have hm := (harmonicCorrection_multiplicative bad).mul invNat_multiplicative
  rw [hm.multiplicative_factorization _ hn]
  apply Finset.prod_congr rfl
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  dsimp only
  rw [selberg_weight_prime_pow bad hpr two, if_neg (Finsupp.mem_support_iff.mp hp)]

end SGUpperLocal

namespace SGUpperLocal

/-- The explicit squarefree Selberg weights have a logarithmic partial sum
with a remainder bounded independently of the upper endpoint. -/
theorem selberg_denominator_bound (bad : Finset ℕ) (two : 2 ∈ bad) {N : ℕ} (hn : 0 < N) :
    |(∑ n ∈ Finset.Ioc 0 N, (harmonicCorrection bad * invNat) n) -
      (∑' n : ℕ, harmonicCorrection bad n) * Real.log N| ≤
      2 * ∑' n : ℕ, |harmonicCorrection bad n| * Real.log (2 * (n : ℝ)) :=
  SGHarmonic.bounded_remainder _ (selberg_correction_summable bad two) hn

end SGUpperLocal

namespace SGDivisorError

/-- Grouping divisor pairs by their least common multiple costs at most the
square of the divisor count for the resulting modulus. -/
theorem grouped_upper (ds mods : Finset ℕ) (weight error : ℕ → ℝ)
    (hs : ∀ d ∈ ds, ∀ e ∈ ds, d.lcm e ∈ mods)
    (hm : ∀ m ∈ mods, m ≠ 0)
    (hw : ∀ d ∈ ds, |weight d| ≤ 1)
    (he : ∀ m ∈ mods, 0 ≤ error m) :
    ∑ d ∈ ds, ∑ e ∈ ds, |weight d * weight e| * error (d.lcm e) ≤
      ∑ m ∈ mods, (m.divisors.card : ℝ)^2 * error m := by
  let pairs := ds ×ˢ ds
  let f := fun p : ℕ × ℕ => p.1.lcm p.2
  have hmap : ∀ p ∈ pairs, f p ∈ mods := by
    intro p hp
    obtain ⟨hd,he'⟩ := Finset.mem_product.mp hp
    exact hs _ hd _ he'
  calc
    _ ≤ ∑ d ∈ ds, ∑ e ∈ ds, error (d.lcm e) := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro e hem
      rw [abs_mul]
      have h := mul_le_mul (hw d hd) (hw e hem) (abs_nonneg _) (by norm_num)
      exact mul_le_of_le_one_left (he _ (hs _ hd _ hem)) (by simpa using h)
    _ = ∑ p ∈ pairs, error (f p) := (Finset.sum_product' _ _ _).symm
    _ = ∑ m ∈ mods, ∑ p ∈ pairs with f p = m, error m :=
      (Finset.sum_fiberwise_of_maps_to' hmap error).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro m hm'
      have sub : (pairs.filter (fun p => f p = m)) ⊆ m.divisors ×ˢ m.divisors := by
        intro p hp
        have eq := (Finset.mem_filter.mp hp).2
        apply Finset.mem_product.mpr
        refine ⟨Nat.mem_divisors.mpr ⟨?_, hm _ hm'⟩, Nat.mem_divisors.mpr ⟨?_, hm _ hm'⟩⟩
        · rw [← eq]; exact Nat.dvd_lcm_left _ _
        · rw [← eq]; exact Nat.dvd_lcm_right _ _
      have h := Finset.card_le_card sub
      rw [Finset.card_product] at h
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (he _ hm')
      rw [pow_two]
      exact_mod_cast h

end SGDivisorError

namespace SGDivisorError

/-- Cauchy-Schwarz converts the divisor-weighted error into the product
of an unweighted distribution error and a fourth-divisor-moment bound. -/
theorem error_square (mods : Finset ℕ) (δ major : ℕ → ℝ)
    (hδ : ∀ m ∈ mods, 0 ≤ δ m) (hmaj : ∀ m ∈ mods, δ m ≤ major m) :
    (∑ m ∈ mods, (m.divisors.card : ℝ)^2 * δ m)^2 ≤
      (∑ m ∈ mods, δ m) * ∑ m ∈ mods, (m.divisors.card : ℝ)^4 * major m := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul mods hδ
  · intro m hm
    have := (hδ m hm).trans (hmaj m hm)
    positivity
  · intro m hm
    have w := mul_le_mul_of_nonneg_left (hmaj m hm) (show 0 ≤ (m.divisors.card:ℝ)^4 by positivity)
    calc
      ((m.divisors.card:ℝ)^2 * δ m)^2 = δ m * ((m.divisors.card:ℝ)^4 * δ m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w (hδ m hm)
end SGDivisorError

/-- For a model depending only on the least common multiple, the entire
remainder is controlled by the weighted discrepancies of single progressions. -/
theorem SophieGermain.SwitchData.error_le_lcm_sum {pool : Finset ℕ}
    (d : SophieGermain.SwitchData pool) (mods : Finset ℕ) (expected : ℕ → ℝ)
    (hs : ∀ u ∈ d.divisors, ∀ v ∈ d.divisors, u.lcm v ∈ mods)
    (hm : ∀ m ∈ mods, m ≠ 0) (hw : ∀ u ∈ d.divisors, |d.weight u| ≤ 1)
    (hmodel : ∀ u ∈ d.divisors, ∀ v ∈ d.divisors, d.model u v = expected (u.lcm v)) :
    d.error ≤ ∑ m ∈ mods, (m.divisors.card : ℝ)^2 *
      |(∑ p ∈ pool, if m ∣ p then (1:ℝ) else 0) - expected m| := by
  let discrepancy := fun m : ℕ =>
    |(∑ p ∈ pool, if m ∣ p then (1:ℝ) else 0) - expected m|
  apply le_trans _ (SGDivisorError.grouped_upper _ mods d.weight discrepancy hs hm hw
    (fun _ _ => abs_nonneg _))
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  simp only [discrepancy, hmodel u hu v hv, Nat.lcm_dvd_iff]

namespace SGMoment

/-- An accuracy budget below one recovers positivity of the integer
prime-pair count exactly, in any finite set of prime inputs. -/
theorem finite_pair_test (inputs : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) (hR : 2*t ≤ 1)
    (precision : (2*t)^2 * ((inputs.filter Nat.Prime).card : ℝ) < 1) :
    (0 < 2 * moment (inputs.filter Nat.Prime) (fun _ => 1) companionExponent t -
        moment (inputs.filter Nat.Prime) (fun _ => 1) companionExponent (2*t)) ↔
      ∃ p ∈ inputs, p.Prime ∧ (2*p+1).Prime := by
  let rows := inputs.filter Nat.Prime
  let genuine := rows.filter fun p => (2*p+1).Prime
  let H := moment rows (fun _ => (1:ℝ)) companionExponent
  have h0 : H 0 = (genuine.card : ℝ) := by
    dsimp only [H, rows, genuine]
    rw [prime_input_moment_zero]
    simp
  have h1 : H 1 = (rows.card : ℝ) := by simp [H, moment]
  have lower := two_moment_lower rows (fun _ => (1:ℝ)) companionExponent (by simp) ht
  have error := two_moment_error rows (fun _ => (1:ℝ)) companionExponent (by simp) ht hR
  change 2*H t-H (2*t) ≤ H 0 at lower
  change (1:ℝ)^2*(H 0-(2*H t-H (2*t))) ≤ (2*t)^2*H 1 at error
  rw [h0] at lower error
  rw [h1, one_pow, one_mul] at error
  change (2*t)^2 * (rows.card:ℝ) < 1 at precision
  change 0 < 2*H t - H (2*t) ↔ _
  have hequiv : 0 < genuine.card ↔ ∃ p ∈ inputs, p.Prime ∧ (2*p+1).Prime := by
    simp [Finset.card_pos, Finset.Nonempty, genuine, rows, and_assoc]
  rw [← hequiv]
  constructor
  · intro h
    exact_mod_cast (h.trans_le lower)
  · intro h
    have hn : (1:ℝ) ≤ genuine.card := by exact_mod_cast h
    linarith

/-- With m prime inputs the prescribed positive argument costs less than
one row of error, even with no estimate of the distribution of factors. -/
theorem finite_pair_test_at_cardinality (inputs : Finset ℕ) :
    let t : ℝ := 1 / (2 * Real.sqrt ((inputs.filter Nat.Prime).card + 1))
    (0 < 2 * moment (inputs.filter Nat.Prime) (fun _ => 1) companionExponent t -
        moment (inputs.filter Nat.Prime) (fun _ => 1) companionExponent (2*t)) ↔
      ∃ p ∈ inputs, p.Prime ∧ (2*p+1).Prime := by
  let m : ℝ := (inputs.filter Nat.Prime).card
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hs : 0 < Real.sqrt (m+1) := Real.sqrt_pos.mpr (by linarith)
  have hs1 : 1 ≤ Real.sqrt (m+1) := by
    calc (1:ℝ) = Real.sqrt 1 := by simp
         _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  have hs2 := Real.sq_sqrt (show 0 ≤ m+1 by linarith)
  apply finite_pair_test
  · positivity
  · change 2*(1/(2*Real.sqrt (m+1))) ≤ 1
    field_simp
    linarith
  · change (2*(1/(2*Real.sqrt (m+1))))^2*m < 1
    field_simp
    nlinarith

end SGMoment

namespace SophieGermain

/-- An unweighted mean discrepancy, together with a trivial majorant having
a controlled fourth divisor moment, suffices for the weighted sieve error.
The auxiliary scale L allows losses by any fixed power of the logarithm. -/
theorem upper_weighted_from_mean
    (B L : ℕ → ℝ) (mods : ℕ → Finset ℕ) (δ major : ℕ → ℕ → ℝ)
    (hB : ∀ X, 0 ≤ B X) (hL : ∀ᶠ X in Filter.atTop, 0 < L X)
    (hδ : ∀ X, ∀ m ∈ mods X, 0 ≤ δ X m)
    (hmaj : ∀ X, ∀ m ∈ mods X, δ X m ≤ major X m)
    (mean : Upper (fun X => B X / L X) (fun X => ∑ m ∈ mods X, δ X m) 0)
    (fourth : ∀ᶠ X in Filter.atTop,
      (∑ m ∈ mods X, (m.divisors.card:ℝ)^4 * major X m) ≤ B X * L X) :
    Upper B (fun X => ∑ m ∈ mods X, (m.divisors.card:ℝ)^2 * δ X m) 0 := by
  intro ε hε
  filter_upwards [mean (ε^2) (sq_pos_of_pos hε), fourth, hL] with X hmean hfour hL'
  simp only [zero_add] at hmean ⊢
  have first := Finset.sum_nonneg (hδ X)
  have sq := SGDivisorError.error_square (mods X) (δ X) (major X) (hδ X) (hmaj X)
  have hfirst : (∑ m ∈ mods X, δ X m) * (∑ m ∈ mods X, (m.divisors.card:ℝ)^4 * major X m) ≤
      (∑ m ∈ mods X, δ X m) * (B X * L X) := mul_le_mul_of_nonneg_left hfour first
  have hlast : (∑ m ∈ mods X, δ X m) * (B X * L X) ≤ (ε * B X)^2 := by
    calc _ ≤ (ε^2*(B X/L X))*(B X * L X) :=
          mul_le_mul_of_nonneg_right hmean (mul_nonneg (hB X) hL'.le)
         _ = (ε * B X)^2 := by field_simp
  have total := (sq.trans hfirst).trans hlast
  exact le_of_sq_le_sq total (mul_nonneg hε.le (hB X))

end SophieGermain

namespace SophieGermain

open Filter Finset Set

private def badTwelve : Finset ℕ := {2, 3}

private noncomputable def twelveLocal (k : ℕ) : ℝ :=
  if k ∈ badTwelve then 1 - 1 / (k : ℝ)
  else ((k : ℝ) - 1)^2 / (k * ((k : ℝ) - 2))

private noncomputable def twelveFactor (k : ℕ) : ℝ :=
  if k.Prime then twelveLocal k else 1

private theorem twelve_hasProd :
    HasProd twelveFactor (∑' n : ℕ, SGUpperLocal.harmonicCorrection badTwelve n) := by
  have hp := SGUpperLocal.selberg_correction_product badTwelve (by simp [badTwelve])
  have h : HasProd (twelveLocal ∘ (↑) : {k : ℕ | k.Prime} → ℝ)
      (∑' n : ℕ, SGUpperLocal.harmonicCorrection badTwelve n) := hp
  apply (hasProd_subtype_iff_mulIndicator.mp h).congr_fun
  intro k
  by_cases hk : k.Prime <;> simp [twelveFactor, Set.mulIndicator, hk]

/-- Finite cancellation of all prime factors above 3. The exceptional
factors at 2 and 3 multiply to 1/4 after including the twin factor at 3. -/
private theorem partial_twelve_cancels (n : ℕ) :
    partialConstant (n + 1) * (∏ k ∈ range (n + 4), twelveFactor k) = 1 / 4 := by
  induction n with
  | zero =>
    have step (m : ℕ) : partialConstant (m+1) = partialConstant m *
        (if (m+3).Prime then 1 - 1 / ((m:ℝ)+2)^2 else 1) := rfl
    rw [step 0]
    norm_num [partialConstant, prod_range_succ, twelveFactor, twelveLocal, badTwelve]
  | succ n ih =>
    rw [show n.succ + 4 = (n + 4) + 1 by omega, prod_range_succ]
    change (partialConstant (n+1) *
      (if (n+4).Prime then 1 - 1 / ((↑(n+1):ℝ)+2)^2 else 1)) *
      ((∏ k ∈ range (n + 4), twelveFactor k) * twelveFactor (n+4)) = _
    rw [mul_mul_mul_comm, ih]
    have hnot : n + 4 ∉ badTwelve := by simp [badTwelve]
    by_cases hp : (n+4).Prime
    · simp only [twelveFactor, hp, if_true, twelveLocal, hnot, if_false, Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat]
      have hn : 0 ≤ (n:ℝ) := by positivity
      have h2 : (n:ℝ) + 2 ≠ 0 := by linarith
      rw [show (n:ℝ)+4-2 = n+2 by ring, show (n:ℝ)+4-1 = n+1+2 by ring]
      field_simp [h2]
      ring
    · simp [twelveFactor, hp]

/-- The signed Selberg correction sum for the modulus 12 is exactly
the reciprocal of four times the twin-prime constant. -/
theorem selberg_correction_twelve_normalization :
    4 * twinConstant * (∑' n : ℕ, SGUpperLocal.harmonicCorrection {2, 3} n) = 1 := by
  have h₁ := partialConstant_tendsto.comp (tendsto_add_atTop_nat 1)
  have h₂ := twelve_hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 4)
  have hlim := h₁.mul h₂
  have hconst : Tendsto (fun n : ℕ => partialConstant (n+1) *
      (∏ k ∈ range (n+4), twelveFactor k)) atTop (nhds (1/4:ℝ)) := by
    simpa only [partial_twelve_cancels] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1/4:ℝ)) atTop (nhds (1/4:ℝ)))
  have heq := tendsto_nhds_unique hlim hconst
  change twinConstant * (∑' n : ℕ, SGUpperLocal.harmonicCorrection {2,3} n) = 1/4 at heq
  linarith

end SophieGermain

/-!
The finite Selberg optimization below is adapted from subfish-zhou/goldbach-lean,
commit 9d4c3a4010d42aedd9e7231bf94386019cfffccc,
MathlibNt/SieveTheory/Selberg/TruncatedOptimalWeights.lean.
https://github.com/subfish-zhou/goldbach-lean/blob/9d4c3a4010d42aedd9e7231bf94386019cfffccc/MathlibNt/SieveTheory/Selberg/TruncatedOptimalWeights.lean
The upstream proofs are licensed under Apache License 2.0, reproduced below.
Adaptations narrow the imports and port the proofs to Lean 4.32.2.
The final lemma combines the optimizer with the finite sieve remainder.
-/
/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 UyNewNas

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
/-! # Finite Selberg optimization with an arbitrary cutoff

The reverse-divisor Möbius construction and its exact quadratic minimum are
proved once. The full-divisor and Liu-source optimizers specialize this result.
The finite algebra is independent of Wang 1962's analytic hypothesis (R*).
-/

open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Finset

namespace AnalyticNumberTheory.Sieve

/-- Standard Moebius sum: `Σ_{d|n} μ(d) = [n=1]`. -/
lemma sum_moebius_eq_one {n : ℕ} :
    (∑ d ∈ n.divisors, (μ d : ℝ)) = if n = 1 then (1 : ℝ) else 0 := by
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] using
    congrArg (fun f : ArithmeticFunction ℝ => f n)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))


/-- For nonzero `e` with `d|e` and `l|e`,
`l|d ↔ e/d | e/l`. This quotient form converts divisibility
by `l` into divisibility of `e/l` for reindexing a restricted
Moebius sum. -/
lemma dvd_iff_div_dvd {e l d : ℕ} (he : e ≠ 0) (hd : d ∣ e) (hl : l ∣ e) :
    l ∣ d ↔ e / d ∣ e / l := by
  constructor
  · exact Nat.div_dvd_div_left hd
  · intro hdl
    have h := Nat.div_dvd_div_left (Nat.div_dvd_of_dvd hl) hdl
    simpa only [Nat.div_div_self hl he, Nat.div_div_self hd he] using h

/-- Restricted Moebius sum: for `l|e` and `e ≠ 0`,
`Σ_{d|e, l|d} μ(e/d) = [e=l]`. -/
lemma sum_moebius_quotient_of_dvd {e l : ℕ} (he : e ≠ 0) (hle : l ∣ e) :
    (∑ d ∈ e.divisors, if l ∣ d then (μ (e / d) : ℝ) else 0) =
      if e = l then (1 : ℝ) else 0 := by
  -- Reindex d ↦ e/d: the condition [l|d] becomes [e/d | e/l].
  have hbij :
      (∑ d ∈ e.divisors, if l ∣ d then (μ (e / d) : ℝ) else 0) =
        ∑ d ∈ e.divisors, if d ∣ e / l then (μ d : ℝ) else 0 := by
    calc
      (∑ d ∈ e.divisors, if l ∣ d then (μ (e / d) : ℝ) else 0)
          = ∑ d ∈ e.divisors, if e / d ∣ e / l then (μ (e / d) : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun d hd => ?_
              simp only [dvd_iff_div_dvd he (Nat.mem_divisors.mp hd).1 hle]
      _ = ∑ d ∈ e.divisors, if d ∣ e / l then (μ d : ℝ) else 0 :=
        Nat.sum_div_divisors e (fun d => if d ∣ e / l then (μ d : ℝ) else 0)
  rw [hbij]
  -- The sum is now Σ_{d|e, d|e/l} μ(d); since e/l divides e, its index set is (e/l).divisors.
  have hfilter : e.divisors.filter (fun d => d ∣ e / l) = (e / l).divisors :=
    Nat.divisors_filter_dvd_of_dvd he (Nat.div_dvd_of_dvd hle)
  rw [← Finset.sum_filter]
  rw [hfilter]
  rw [sum_moebius_eq_one]
  by_cases hel : e = l
  · have hl0 : 0 < l := Nat.pos_of_dvd_of_pos hle (Nat.pos_of_ne_zero he)
    simp [hel]
    exact Nat.div_self hl0
  · have hdiv_ne : e / l ≠ 1 := by
      intro h
      apply hel
      calc
        e = l * (e / l) := by rw [mul_comm, Nat.div_mul_cancel hle]
        _ = l * 1 := by rw [h]
        _ = l := by rw [mul_one]
    simp [hdiv_ne, hel]

end AnalyticNumberTheory.Sieve

namespace MathlibNt.SieveTheory.LiuWeight

private lemma sum_moebius_quotient_of_dvd {e l : ℕ}
    (he : e ≠ 0) (hle : l ∣ e) :
    (∑ d ∈ e.divisors, if l ∣ d then (μ (e / d) : ℝ) else 0) =
      if e = l then (1 : ℝ) else 0 := by
  exact AnalyticNumberTheory.Sieve.sum_moebius_quotient_of_dvd he hle

/-- Reverse-divisor Möbius cancellation, including the case `l ∤ e`. -/
private lemma sum_moebius_quotient {e l : ℕ} (he : e ≠ 0) :
    (∑ d ∈ e.divisors, if l ∣ d then (μ (e / d) : ℝ) else 0) =
      if e = l then (1 : ℝ) else 0 := by
  by_cases hle : l ∣ e
  · exact sum_moebius_quotient_of_dvd he hle
  · have hel : e ≠ l := fun h => hle (h ▸ dvd_refl l)
    rw [if_neg hel]
    apply Finset.sum_eq_zero
    intro d hd
    exact if_neg (fun hld => hle (hld.trans (Nat.mem_divisors.mp hd).1))

/-- Divisors of the sieve product retained by a finite Selberg cutoff. -/
def truncatedSelbergCarrier (S : BoundingSieve) (R : ℕ) : Finset ℕ :=
  S.prodPrimes.divisors.filter (fun d => d ≤ R)

/-- The finite Selberg denominator for an arbitrary bounding sieve and cutoff. -/
noncomputable def truncatedSelbergDenominator (S : BoundingSieve) (R : ℕ) : ℝ :=
  ∑ d ∈ truncatedSelbergCarrier S R, S.selbergTerms d

/-- The diagonal coordinates of the finite truncated Selberg optimizer. -/
noncomputable def truncatedSelbergOptimalX
    (S : BoundingSieve) (R l : ℕ) : ℝ :=
  if l ∈ truncatedSelbergCarrier S R then
    (μ l : ℝ) * S.selbergTerms l / truncatedSelbergDenominator S R
  else 0

/-- Reverse-divisor Möbius inversion of the truncated optimal diagonal coordinates. -/
noncomputable def truncatedSelbergOptimalLambda
    (S : BoundingSieve) (R d : ℕ) : ℝ :=
  if d ∈ truncatedSelbergCarrier S R then
    (∑ e ∈ truncatedSelbergCarrier S R,
      if d ∣ e then (μ (e / d) : ℝ) * truncatedSelbergOptimalX S R e else 0) /
      S.nu d
  else 0

theorem truncatedSelbergDenominator_pos (S : BoundingSieve) {R : ℕ} (hR : 1 ≤ R) :
    0 < truncatedSelbergDenominator S R := by
  have h1 : 1 ∈ truncatedSelbergCarrier S R := by
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨one_dvd _, S.prodPrimes_ne_zero⟩, hR⟩
  exact Finset.sum_pos
    (fun d hd => S.selbergTerms_pos
      ((Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1)) ⟨1, h1⟩

theorem truncatedSelbergOptimalLambda_eq_zero_of_not_mem
    {S : BoundingSieve} {R d : ℕ} (hd : d ∉ truncatedSelbergCarrier S R) :
    truncatedSelbergOptimalLambda S R d = 0 := by
  simp [truncatedSelbergOptimalLambda, hd]

/-- The finite optimizer is supported on divisors of the sieve product below its
cutoff. -/
theorem truncatedSelbergOptimalLambda_support
    {S : BoundingSieve} {R d : ℕ}
    (hd : truncatedSelbergOptimalLambda S R d ≠ 0) :
    d ∣ S.prodPrimes ∧ d ≤ R := by
  by_contra h
  apply hd
  apply truncatedSelbergOptimalLambda_eq_zero_of_not_mem
  intro hmem
  apply h
  exact ⟨(Nat.mem_divisors.mp (Finset.mem_filter.mp hmem).1).1,
    (Finset.mem_filter.mp hmem).2⟩

theorem truncatedSelbergOptimalX_eq_sum_nu_mul_lambda
    (S : BoundingSieve) (R l : ℕ) (hl : l ∈ truncatedSelbergCarrier S R) :
    truncatedSelbergOptimalX S R l =
      ∑ d ∈ S.prodPrimes.divisors,
        if l ∣ d then S.nu d * truncatedSelbergOptimalLambda S R d else 0 := by
  let C := truncatedSelbergCarrier S R
  have hrestrict :
      (∑ d ∈ S.prodPrimes.divisors,
        if l ∣ d then S.nu d * truncatedSelbergOptimalLambda S R d else 0) =
      ∑ d ∈ C, if l ∣ d then S.nu d * truncatedSelbergOptimalLambda S R d else 0 := by
    symm
    apply Finset.sum_subset
    · intro d hd
      exact (Finset.mem_filter.mp hd).1
    · intro d hdP hdC
      rw [truncatedSelbergOptimalLambda_eq_zero_of_not_mem hdC]
      simp
  rw [hrestrict]
  have hcancel : ∀ d ∈ C,
      S.nu d * truncatedSelbergOptimalLambda S R d =
        ∑ e ∈ C, if d ∣ e then
          (μ (e / d) : ℝ) * truncatedSelbergOptimalX S R e else 0 := by
    intro d hd
    have hdP : d ∣ S.prodPrimes :=
      (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hnu : S.nu d ≠ 0 := S.nu_ne_zero hdP
    rw [truncatedSelbergOptimalLambda, if_pos hd]
    field_simp [hnu]
    rfl
  have hexpand :
      (∑ d ∈ C, if l ∣ d then S.nu d *
        truncatedSelbergOptimalLambda S R d else 0) =
      ∑ d ∈ C, if l ∣ d then
        (∑ e ∈ C, if d ∣ e then (μ (e / d) : ℝ) *
          truncatedSelbergOptimalX S R e else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hld : l ∣ d
    · rw [if_pos hld, if_pos hld, hcancel d hd]
    · simp [hld]
  rw [hexpand]
  have hdouble :
      (∑ d ∈ C, if l ∣ d then
        (∑ e ∈ C, if d ∣ e then (μ (e / d) : ℝ) *
          truncatedSelbergOptimalX S R e else 0) else 0) =
      ∑ d ∈ C, ∑ e ∈ C, if l ∣ d then
        (if d ∣ e then (μ (e / d) : ℝ) *
          truncatedSelbergOptimalX S R e else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hld : l ∣ d
    · simp only [hld, if_true]
    · simp only [hld, if_false, Finset.sum_const_zero]
  rw [hdouble]
  rw [Finset.sum_comm]
  have hinner : ∀ e ∈ C,
      (∑ d ∈ C, if l ∣ d then
        (if d ∣ e then (μ (e / d) : ℝ) else 0) else 0) =
        if e = l then (1 : ℝ) else 0 := by
    intro e he
    have heP : e ∣ S.prodPrimes :=
      (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1
    have he0 : e ≠ 0 := Nat.ne_of_gt <|
      Nat.pos_of_dvd_of_pos heP (Nat.pos_of_ne_zero S.prodPrimes_ne_zero)
    have hfilt :
        C.filter (fun d => l ∣ d ∧ d ∣ e) =
          e.divisors.filter (fun d => l ∣ d) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨hdC, hld, hde⟩
        exact ⟨⟨hde, he0⟩, hld⟩
      · rintro ⟨⟨hde, _⟩, hld⟩
        have hdP : d ∣ S.prodPrimes := hde.trans heP
        have hdR : d ≤ R :=
          (Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hde).trans
            (Finset.mem_filter.mp he).2
        exact ⟨Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hdP, S.prodPrimes_ne_zero⟩, hdR⟩, hld, hde⟩
    calc
      (∑ d ∈ C, if l ∣ d then
          (if d ∣ e then (μ (e / d) : ℝ) else 0) else 0) =
          ∑ d ∈ C.filter (fun d => l ∣ d ∧ d ∣ e),
            (μ (e / d) : ℝ) := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro d hd
              by_cases hld : l ∣ d <;> by_cases hde : d ∣ e <;>
                simp [hld, hde]
      _ = ∑ d ∈ e.divisors, if l ∣ d then
            (μ (e / d) : ℝ) else 0 := by
              rw [hfilt, Finset.sum_filter]
      _ = if e = l then (1 : ℝ) else 0 := by
        exact sum_moebius_quotient he0
  symm
  calc
    (∑ e ∈ C, ∑ d ∈ C, if l ∣ d then
        (if d ∣ e then (μ (e / d) : ℝ) *
          truncatedSelbergOptimalX S R e else 0) else 0) =
        ∑ e ∈ C, truncatedSelbergOptimalX S R e *
          (∑ d ∈ C, if l ∣ d then
            (if d ∣ e then (μ (e / d) : ℝ) else 0) else 0) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hld : l ∣ d <;> by_cases hde : d ∣ e <;>
        simp [hld, hde, mul_comm]
    _ = ∑ e ∈ C, truncatedSelbergOptimalX S R e *
          (if e = l then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [hinner e he]
    _ = truncatedSelbergOptimalX S R l := by
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' C l, if_pos (by simpa [C] using hl)]

/-- The reverse-divisor construction is normalized at one. -/
theorem truncatedSelbergOptimalLambda_one
    (S : BoundingSieve) {R : ℕ} (hR : 1 ≤ R) :
    truncatedSelbergOptimalLambda S R 1 = 1 := by
  let C := truncatedSelbergCarrier S R
  let G := truncatedSelbergDenominator S R
  have hG : 0 < G := truncatedSelbergDenominator_pos S hR
  have h1 : 1 ∈ C := by
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨one_dvd _, S.prodPrimes_ne_zero⟩, hR⟩
  rw [truncatedSelbergOptimalLambda, if_pos h1]
  have hsum :
      (∑ e ∈ C, if 1 ∣ e then
        (μ (e / 1) : ℝ) * truncatedSelbergOptimalX S R e else 0) = 1 := by
    calc
      (∑ e ∈ C, if 1 ∣ e then
          (μ (e / 1) : ℝ) * truncatedSelbergOptimalX S R e else 0) =
          ∑ e ∈ C, S.selbergTerms e / G := by
        apply Finset.sum_congr rfl
        intro e he
        have hesq : Squarefree e :=
          S.squarefree_of_mem_divisors_prodPrimes (Finset.mem_filter.mp he).1
        have hmu : ((μ e : ℤ) : ℝ) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hesq
        rw [if_pos (one_dvd e), Nat.div_one, truncatedSelbergOptimalX, if_pos he]
        calc
          (μ e : ℝ) * ((μ e : ℝ) * S.selbergTerms e / G) =
              ((μ e : ℝ) ^ 2) * S.selbergTerms e / G := by ring
          _ = S.selbergTerms e / G := by rw [hmu, one_mul]
      _ = 1 := by
        rw [← Finset.sum_div, show (∑ e ∈ C, S.selbergTerms e) = G by rfl]
        exact div_self hG.ne'
  rw [hsum, S.nu_mult.map_one]
  norm_num

theorem sum_nu_mul_truncatedSelbergOptimalLambda_eq_optimalX
    (S : BoundingSieve) (R l : ℕ) (hlP : l ∣ S.prodPrimes) :
    (∑ d ∈ S.prodPrimes.divisors,
      if l ∣ d then S.nu d * truncatedSelbergOptimalLambda S R d else 0) =
      truncatedSelbergOptimalX S R l := by
  by_cases hl : l ∈ truncatedSelbergCarrier S R
  · exact (truncatedSelbergOptimalX_eq_sum_nu_mul_lambda S R l hl).symm
  · rw [truncatedSelbergOptimalX, if_neg hl]
    apply Finset.sum_eq_zero
    intro d hd
    by_cases hld : l ∣ d
    · have hd0 : d ≠ 0 := Nat.ne_of_gt <|
        Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1
          (Nat.pos_of_ne_zero S.prodPrimes_ne_zero)
      have hLam : truncatedSelbergOptimalLambda S R d = 0 := by
        apply truncatedSelbergOptimalLambda_eq_zero_of_not_mem
        intro hdC
        apply hl
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr
              ⟨hlP, S.prodPrimes_ne_zero⟩,
            (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hld).trans
              (Finset.mem_filter.mp hdC).2⟩
      simp [hld, hLam]
    · simp [hld]

/-- Exact finite Selberg minimization for a cutoff-supported optimizer. -/
theorem mainSum_truncatedSelbergOptimalLambda
    (S : BoundingSieve) {R : ℕ} (hR : 1 ≤ R) :
    S.mainSum (BoundingSieve.lambdaSquared (truncatedSelbergOptimalLambda S R)) =
      1 / truncatedSelbergDenominator S R := by
  let C := truncatedSelbergCarrier S R
  let G := truncatedSelbergDenominator S R
  have hG : 0 < G := truncatedSelbergDenominator_pos S hR
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hdiag :
      (∑ l ∈ S.prodPrimes.divisors, (S.selbergTerms l)⁻¹ *
        (∑ d ∈ S.prodPrimes.divisors,
          if l ∣ d then S.nu d * truncatedSelbergOptimalLambda S R d else 0) ^ 2) =
        ∑ l ∈ C, S.selbergTerms l / G ^ 2 := by
    unfold C truncatedSelbergCarrier
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro l hl
    by_cases hlR : l ≤ R
    · rw [if_pos hlR]
      have hlP : l ∣ S.prodPrimes := (Nat.mem_divisors.mp hl).1
      have hlC : l ∈ truncatedSelbergCarrier S R :=
        Finset.mem_filter.mpr ⟨hl, hlR⟩
      rw [sum_nu_mul_truncatedSelbergOptimalLambda_eq_optimalX S R l hlP,
        truncatedSelbergOptimalX, if_pos hlC]
      have hterm : S.selbergTerms l ≠ 0 :=
        (S.selbergTerms_pos hlP).ne'
      have hmu : ((μ l : ℤ) : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (S.squarefree_of_mem_divisors_prodPrimes hl)
      change (S.selbergTerms l)⁻¹ *
          ((μ l : ℝ) * S.selbergTerms l / G) ^ 2 =
        S.selbergTerms l / G ^ 2
      field_simp [hterm, hG.ne']
      rw [hmu]
    · rw [if_neg hlR]
      have hlP : l ∣ S.prodPrimes := (Nat.mem_divisors.mp hl).1
      rw [sum_nu_mul_truncatedSelbergOptimalLambda_eq_optimalX S R l hlP,
        truncatedSelbergOptimalX, if_neg]
      · simp
      · simp [truncatedSelbergCarrier, hlR]
  change
    (∑ l ∈ S.prodPrimes.divisors, (S.selbergTerms l)⁻¹ *
      (∑ d ∈ S.prodPrimes.divisors,
        if l ∣ d then S.nu d * truncatedSelbergOptimalLambda S R d else 0) ^ 2) =
      1 / G
  rw [hdiag, ← Finset.sum_div]
  change (∑ l ∈ C, S.selbergTerms l) / G ^ 2 = 1 / G
  rw [show (∑ l ∈ C, S.selbergTerms l) = G by rfl]
  field_simp [hG.ne']


private theorem truncatedSelberg_packet_le_denominator
    {S : BoundingSieve} {R d : ℕ} (hd : d ∈ truncatedSelbergCarrier S R) :
    (∑ e ∈ truncatedSelbergCarrier S R,
      if d ∣ e then S.selbergTerms e else 0) * (S.nu d)⁻¹ ≤
      truncatedSelbergDenominator S R := by
  let C := truncatedSelbergCarrier S R
  let D := C.filter (d ∣ ·)
  let P := D ×ˢ d.divisors
  let f : ℕ × ℕ → ℕ := fun x => (x.1 / d) * x.2
  have hdP : d ∣ S.prodPrimes :=
    (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  have hd0 : d ≠ 0 := Nat.ne_of_gt <|
    Nat.pos_of_dvd_of_pos hdP (Nat.pos_of_ne_zero S.prodPrimes_ne_zero)
  have hdivsum : (∑ k ∈ d.divisors, S.selbergTerms k) =
      S.selbergTerms d * (S.nu d)⁻¹ := by
    calc
      (∑ k ∈ d.divisors, S.selbergTerms k) =
          ∑ k ∈ S.prodPrimes.divisors, if k ∣ d then S.selbergTerms k else 0 := by
            rw [← Finset.sum_filter,
              Nat.divisors_filter_dvd_of_dvd S.prodPrimes_ne_zero hdP]
      _ = S.selbergTerms d * (S.nu d)⁻¹ :=
        S.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP
  have hpacket : ∀ e ∈ D,
      (∑ k ∈ d.divisors, S.selbergTerms ((e / d) * k)) =
        S.selbergTerms e * (S.nu d)⁻¹ := by
    intro e he
    have heC : e ∈ C := (Finset.mem_filter.mp he).1
    have hde : d ∣ e := (Finset.mem_filter.mp he).2
    have heP : e ∣ S.prodPrimes :=
      (Nat.mem_divisors.mp (Finset.mem_filter.mp heC).1).1
    have hesq : Squarefree e :=
      S.squarefree_of_mem_divisors_prodPrimes (by
        simpa [C] using (Finset.mem_filter.mp heC).1)
    have hemul : d * (e / d) = e := Nat.mul_div_cancel' hde
    have hcop : d.Coprime (e / d) := by
      apply Nat.coprime_of_squarefree_mul
      rwa [hemul]
    calc
      (∑ k ∈ d.divisors, S.selbergTerms ((e / d) * k)) =
          S.selbergTerms (e / d) * ∑ k ∈ d.divisors, S.selbergTerms k := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            exact S.selbergTerms_isMultiplicative.map_mul_of_coprime
              (hcop.symm.of_dvd_right (Nat.mem_divisors.mp hk).1)
      _ = S.selbergTerms (e / d) *
          (S.selbergTerms d * (S.nu d)⁻¹) := by rw [hdivsum]
      _ = S.selbergTerms e * (S.nu d)⁻¹ := by
        rw [← mul_assoc,
          ← S.selbergTerms_isMultiplicative.map_mul_of_coprime hcop.symm]
        rw [mul_comm (e / d) d, hemul]
  have hinj : Set.InjOn f P := by
    intro x hx y hy hxy
    change (x.1 / d) * x.2 = (y.1 / d) * y.2 at hxy
    have hxmem := Finset.mem_product.mp hx
    have hymem := Finset.mem_product.mp hy
    have hxde : d ∣ x.1 := (Finset.mem_filter.mp hxmem.1).2
    have hyde : d ∣ y.1 := (Finset.mem_filter.mp hymem.1).2
    have hxcop : (x.1 / d).Coprime d :=
      (Nat.coprime_of_squarefree_mul (by
        rw [Nat.mul_div_cancel' hxde]
        exact S.squarefree_of_mem_divisors_prodPrimes
          (Finset.mem_filter.mp (Finset.mem_filter.mp hxmem.1).1).1)).symm
    have hycop : (y.1 / d).Coprime d :=
      (Nat.coprime_of_squarefree_mul (by
        rw [Nat.mul_div_cancel' hyde]
        exact S.squarefree_of_mem_divisors_prodPrimes
          (Finset.mem_filter.mp (Finset.mem_filter.mp hymem.1).1).1)).symm
    have hk : x.2 = y.2 := by
      have hg := congrArg (fun n => Nat.gcd n d) hxy
      rw [Nat.gcd_mul_of_coprime_of_dvd hxcop (Nat.mem_divisors.mp hxmem.2).1,
        Nat.gcd_mul_of_coprime_of_dvd hycop (Nat.mem_divisors.mp hymem.2).1] at hg
      exact hg
    have hkpos : 0 < x.2 := Nat.pos_of_dvd_of_pos
      (Nat.mem_divisors.mp hxmem.2).1 (Nat.pos_of_ne_zero hd0)
    have hquot : x.1 / d = y.1 / d := by
      rw [hk] at hxy
      exact Nat.mul_right_cancel (hk ▸ hkpos) hxy
    apply Prod.ext
    · calc
        x.1 = d * (x.1 / d) := (Nat.mul_div_cancel' hxde).symm
        _ = d * (y.1 / d) := by rw [hquot]
        _ = y.1 := Nat.mul_div_cancel' hyde
    · exact hk
  have himage : P.image f ⊆ C := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨x, hx, rfl⟩ := hn
    have hxmem := Finset.mem_product.mp hx
    have hxC : x.1 ∈ C := (Finset.mem_filter.mp hxmem.1).1
    have hxde : d ∣ x.1 := (Finset.mem_filter.mp hxmem.1).2
    have hxeP : x.1 ∣ S.prodPrimes :=
      (Nat.mem_divisors.mp (Finset.mem_filter.mp hxC).1).1
    have hfxe : f x ∣ x.1 := by
      rw [show x.1 = (x.1 / d) * d by exact (Nat.div_mul_cancel hxde).symm]
      exact Nat.mul_dvd_mul_left (x.1 / d) (Nat.mem_divisors.mp hxmem.2).1
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨hfxe.trans hxeP, S.prodPrimes_ne_zero⟩, ?_⟩
    exact (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hxeP
      (Nat.pos_of_ne_zero S.prodPrimes_ne_zero)) hfxe).trans (Finset.mem_filter.mp hxC).2
  have hnonneg : ∀ n ∈ C, 0 ≤ S.selbergTerms n := by
    intro n hn
    exact (S.selbergTerms_pos
      (Nat.mem_divisors.mp (Finset.mem_filter.mp hn).1).1).le
  change (∑ e ∈ C, if d ∣ e then S.selbergTerms e else 0) *
    (S.nu d)⁻¹ ≤ _
  rw [← Finset.sum_filter]
  change (∑ e ∈ D, S.selbergTerms e) * (S.nu d)⁻¹ ≤ _
  calc
    (∑ e ∈ D, S.selbergTerms e) * (S.nu d)⁻¹ =
        ∑ e ∈ D, ∑ k ∈ d.divisors, S.selbergTerms ((e / d) * k) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e he
      exact (hpacket e he).symm
    _ = ∑ x ∈ P, S.selbergTerms (f x) := by
      exact (Finset.sum_product D d.divisors (fun x => S.selbergTerms (f x))).symm
    _ = ∑ n ∈ P.image f, S.selbergTerms n := by
      exact (Finset.sum_image hinj).symm
    _ ≤ ∑ n ∈ C, S.selbergTerms n :=
      Finset.sum_le_sum_of_subset_of_nonneg himage (fun n hn _ => hnonneg n hn)
    _ = truncatedSelbergDenominator S R := by rfl

/-- Every cutoff-supported finite optimal coefficient has the Selberg bound. -/
theorem abs_truncatedSelbergOptimalLambda_le_one
    (S : BoundingSieve) {R d : ℕ} (hR : 1 ≤ R) :
    |truncatedSelbergOptimalLambda S R d| ≤ 1 := by
  by_cases hd : d ∈ truncatedSelbergCarrier S R
  · let C := truncatedSelbergCarrier S R
    let G := truncatedSelbergDenominator S R
    have hG : 0 < G := truncatedSelbergDenominator_pos S hR
    have hdP : d ∣ S.prodPrimes :=
      (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hnu : 0 < S.nu d := S.nu_pos_of_dvd_prodPrimes hdP
    have hsumabs :
        (∑ e ∈ C, |if d ∣ e then
          (μ (e / d) : ℝ) * truncatedSelbergOptimalX S R e else 0|) =
          (∑ e ∈ C, if d ∣ e then S.selbergTerms e else 0) / G := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro e he
      by_cases hde : d ∣ e
      · have hesq : Squarefree e :=
          S.squarefree_of_mem_divisors_prodPrimes (Finset.mem_filter.mp he).1
        have hqsq : Squarefree (e / d) :=
          hesq.squarefree_of_dvd (Nat.div_dvd_of_dvd hde)
        have hmue : |(μ e : ℝ)| = 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hesq
        have hmuq : |(μ (e / d) : ℝ)| = 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hqsq
        have hterm : 0 < S.selbergTerms e := S.selbergTerms_pos
          ((Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1)
        rw [if_pos hde, truncatedSelbergOptimalX, if_pos he, abs_mul, abs_div,
          abs_mul, hmuq, hmue, abs_of_pos hterm, abs_of_pos hG]
        rw [if_pos hde]
        ring
      · simp [hde]
    rw [truncatedSelbergOptimalLambda, if_pos hd, abs_div, abs_of_pos hnu]
    calc
      |∑ e ∈ C, if d ∣ e then
          (μ (e / d) : ℝ) * truncatedSelbergOptimalX S R e else 0| / S.nu d ≤
          (∑ e ∈ C, |if d ∣ e then
            (μ (e / d) : ℝ) * truncatedSelbergOptimalX S R e else 0|) / S.nu d :=
        div_le_div_of_nonneg_right
          (Finset.abs_sum_le_sum_abs (fun e => if d ∣ e then
            (μ (e / d) : ℝ) * truncatedSelbergOptimalX S R e else 0) C) hnu.le
      _ = ((∑ e ∈ C, if d ∣ e then S.selbergTerms e else 0) *
          (S.nu d)⁻¹) / G := by
        rw [hsumabs]
        field_simp [hG.ne', hnu.ne']
      _ ≤ G / G := div_le_div_of_nonneg_right
        (truncatedSelberg_packet_le_denominator hd) hG.le
      _ = 1 := div_self hG.ne'
  · rw [truncatedSelbergOptimalLambda_eq_zero_of_not_mem hd]
    simp

end MathlibNt.SieveTheory.LiuWeight

namespace SGOptimized

open MathlibNt.SieveTheory.LiuWeight

/-- A supported, normalized weight of absolute value at most one attains the
reciprocal truncated divisor sum and gives the finite sifted-mass bound. -/
theorem finite_upper (S : BoundingSieve) {R : ℕ} (hR : 1 ≤ R) :
    ∃ w : ℕ → ℝ, w 1 = 1 ∧ (∀ d, |w d| ≤ 1) ∧
      (∀ d, w d ≠ 0 → d ∣ S.prodPrimes ∧ d ≤ R) ∧
      S.mainSum (BoundingSieve.lambdaSquared w) = 1 / truncatedSelbergDenominator S R ∧
      S.siftedSum ≤ S.totalMass / truncatedSelbergDenominator S R +
        S.errSum (BoundingSieve.lambdaSquared w) := by
  let w := truncatedSelbergOptimalLambda S R
  have h1 : w 1 = 1 := truncatedSelbergOptimalLambda_one S hR
  have hmain := mainSum_truncatedSelbergOptimalLambda S hR
  refine ⟨w, h1, (fun _ => abs_truncatedSelbergOptimalLambda_le_one S hR),
    (fun _ => truncatedSelbergOptimalLambda_support), hmain, ?_⟩
  have h := S.siftedSum_le_mainSum_errSum_of_upperMoebius (BoundingSieve.lambdaSquared w)
    (BoundingSieve.upperMoebius_lambdaSquared w h1)
  rw [show S.mainSum (BoundingSieve.lambdaSquared w) = _ from hmain, mul_one_div] at h
  exact h

end SGOptimized

namespace SGOptimized

open MathlibNt.SieveTheory.LiuWeight

noncomputable def invPhi : ArithmeticFunction ℝ :=
  ⟨fun n => 1 / (n.totient : ℝ), by simp⟩

private theorem invPhi_mult : invPhi.IsMultiplicative := by
  constructor
  · simp [invPhi]
  · intro m n hc
    change 1 / (((m*n).totient : ℕ) : ℝ) = _
    rw [Nat.totient_mul hc, Nat.cast_mul]
    change 1 / ((m.totient : ℝ) * n.totient) = 1 / (m.totient : ℝ) * (1 / n.totient)
    simp [one_div, mul_comm]

noncomputable def rowSieve (rows : Finset ℕ) (P : ℕ) (sf : Squarefree P)
    (oddP : ¬2 ∣ P) (M : ℝ) : BoundingSieve where
  support := rows
  prodPrimes := P
  prodPrimes_squarefree := sf
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := M
  nu := invPhi
  nu_mult := invPhi_mult
  nu_pos_of_prime := by
    intro p hp _
    change 0 < 1 / (p.totient : ℝ)
    exact one_div_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hd
    have hn : p ≠ 2 := fun h => oddP (h ▸ hd)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    change 1 / (p.totient : ℝ) < 1
    rw [Nat.totient_prime hp]
    have ht : 1 < ((p-1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < p-1 by omega)
    exact (div_lt_one (zero_lt_one.trans ht)).2 ht

private theorem rowTerm (rows : Finset ℕ) (P : ℕ) (sf : Squarefree P)
    (oddP : ¬2 ∣ P) (M : ℝ) {d : ℕ} (hd : d ∣ P) :
    (rowSieve rows P sf oddP M).selbergTerms d =
      ∏ p ∈ d.primeFactors, (1 / ((p : ℝ)-2)) := by
  let S := rowSieve rows P sf oddP M
  change S.selbergTerms d = _
  rw [BoundingSieve.selbergTerms_apply, ← S.prod_primeFactors_nu hd, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hn : p ≠ 2 := fun he => oddP (he ▸ (Nat.dvd_of_mem_primeFactors hp).trans hd)
  have hp3 : 3 ≤ p := by have := hpr.two_le; omega
  have hx : 3 ≤ (p : ℝ) := by exact_mod_cast hp3
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
  change (1 / (p.totient:ℝ)) * (1 - 1 / (p.totient:ℝ))⁻¹ = _
  rw [Nat.totient_prime hpr, Nat.cast_sub hpr.one_le, Nat.cast_one]
  have hid : 1 - 1/((p : ℝ)-1) = ((p:ℝ)-2)/(p-1) := by field_simp; ring
  rw [hid]
  field_simp

/-- Finite upper sieve for actual raw candidates. The input primes must survive
the chosen squarefree odd sieve modulus. The sieve model is M/φ(d); the
right-hand side retains its actual divisibility discrepancies on the raw rows. -/
theorem row_prime_upper (rows : Finset ℕ) (P R : ℕ) (sf : Squarefree P)
    (oddP : ¬2 ∣ P) (M : ℝ) (hR : 1 ≤ R)
    (survive : ∀ n ∈ rows, n.Prime → ¬ n ∣ P) :
    ∃ w : ℕ → ℝ, w 1 = 1 ∧ (∀ d, |w d| ≤ 1) ∧
      (∀ d, w d ≠ 0 → d ∣ P ∧ d ≤ R) ∧
      (∑ n ∈ rows, if n.Prime then (1 : ℝ) else 0) ≤
      M / (∑ d ∈ P.divisors with d ≤ R, ∏ p ∈ d.primeFactors, 1 / ((p : ℝ)-2)) +
      ∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared w d| *
        |(∑ n ∈ rows, if d ∣ n then (1:ℝ) else 0) - M / (d.totient : ℝ)| := by
  let S := rowSieve rows P sf oddP M
  obtain ⟨w,h1,hw,hs,_,hb⟩ := finite_upper S hR
  refine ⟨w,h1,hw,hs,?_⟩
  have hP : (∑ n ∈ rows, if n.Prime then (1:ℝ) else 0) ≤ S.siftedSum := by
    apply Finset.sum_le_sum
    intro n hn
    change (if n.Prime then (1:ℝ) else 0) ≤ (if P.Coprime n then 1 else 0)
    by_cases hp : n.Prime
    · have hc : P.Coprime n := Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr (survive n hn hp))
      rw [if_pos hp, if_pos hc]
    · rw [if_neg hp]
      split_ifs <;> norm_num
  have hden : truncatedSelbergDenominator S R =
      ∑ d ∈ P.divisors with d ≤ R, ∏ p ∈ d.primeFactors, 1 / ((p : ℝ)-2) := by
    apply Finset.sum_congr rfl
    intro d hd
    exact rowTerm rows P sf oddP M (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  rw [hden] at hb
  apply (hP.trans hb).trans_eq
  apply congrArg (fun t : ℝ => M / _ + t)
  apply Finset.sum_congr rfl
  intro d _
  change _ * |(∑ n ∈ rows, if d ∣ n then (1:ℝ) else 0) - (1 / (d.totient : ℝ)) * M| = _
  rw [div_eq_mul_inv M, one_div, mul_comm _ M]

/-- Squaring the cutoff weights costs at most the square of the divisor count,
and only discrepancy moduli at most R² can contribute. -/
theorem lambdaSquared_envelope (w : ℕ → ℝ) {R d : ℕ}
    (hw : ∀ n, |w n| ≤ 1) (hs : ∀ n, w n ≠ 0 → n ≤ R) :
    |BoundingSieve.lambdaSquared w d| ≤
      if d ≤ R^2 then (d.divisors.card : ℝ)^2 else 0 := by
  unfold BoundingSieve.lambdaSquared
  by_cases hd : d ≤ R^2
  · rw [if_pos hd]
    calc
      _ ≤ ∑ i ∈ d.divisors, |∑ j ∈ d.divisors,
          if d = i.lcm j then w i * w j else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ d.divisors, ∑ j ∈ d.divisors,
          |if d = i.lcm j then w i * w j else 0| := by
        exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ d.divisors, ∑ _j ∈ d.divisors, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        split_ifs
        · rw [abs_mul]
          exact (mul_le_mul (hw i) (hw j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        · simp
      _ = _ := by simp [sq]
  · rw [if_neg hd]
    suffices hh : (∑ i ∈ d.divisors, ∑ j ∈ d.divisors,
        if d = i.lcm j then w i * w j else 0) = 0 by simp [hh]
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    split_ifs with hij
    · by_cases hwi : w i = 0
      · simp [hwi]
      by_cases hwj : w j = 0
      · simp [hwj]
      exact (hd (hij ▸ (Nat.lcm_le_mul (Nat.pos_of_mem_divisors hi) (Nat.pos_of_mem_divisors hj)).trans
        (by simpa only [sq] using (Nat.mul_le_mul (hs i hwi) (hs j hwj))))).elim
    · rfl

/-- Actual finite row count with the optimizer eliminated. -/
theorem row_prime_upper_explicit (rows : Finset ℕ) (P R : ℕ) (sf : Squarefree P)
    (oddP : ¬2 ∣ P) (M : ℝ) (hR : 1 ≤ R)
    (survive : ∀ n ∈ rows, n.Prime → ¬ n ∣ P) :
    (∑ n ∈ rows, if n.Prime then (1 : ℝ) else 0) ≤
      M / (∑ d ∈ P.divisors with d ≤ R, ∏ p ∈ d.primeFactors, 1 / ((p : ℝ)-2)) +
      ∑ d ∈ P.divisors with d ≤ R^2, (d.divisors.card : ℝ)^2 *
        |(∑ n ∈ rows, if d ∣ n then (1:ℝ) else 0) - M / (d.totient : ℝ)| := by
  obtain ⟨w,_,hw,hs,hbound⟩ := row_prime_upper rows P R sf oddP M hR survive
  apply hbound.trans
  apply add_le_add_right
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro d _
  have hc := lambdaSquared_envelope w (R := R) (d := d) hw (fun n h => (hs n h).2)
  by_cases h : d ≤ R^2
  · rw [if_pos h] at hc ⊢
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  · rw [if_neg h] at hc ⊢
    exact mul_nonpos_of_nonpos_of_nonneg hc (abs_nonneg _)

end SGOptimized

namespace SophieGermain

/-- Odd primes up to the sieve cutoff, excluding prime divisors of the
fixed progression modulus. -/
def sievePrimes (Q R : ℕ) : Finset ℕ :=
  (Finset.range (R+1)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ ¬p ∣ Q)

def sieveProduct (Q R : ℕ) : ℕ := ∏ p ∈ sievePrimes Q R, p

theorem sieveProduct_squarefree (Q R : ℕ) : Squarefree (sieveProduct Q R) := by
  have prime {p : ℕ} (hp : p ∈ sievePrimes Q R) : p.Prime := (Finset.mem_filter.mp hp).2.1
  apply Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq => ?_)
      (fun _ hp => (prime hp).squarefree)
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (prime hp) (prime hq)).mpr hpq

theorem prime_dvd_sieveProduct (Q R : ℕ) {p : ℕ} (hp : p.Prime) :
    p ∣ sieveProduct Q R ↔ p ∈ sievePrimes Q R := by
  change p ∣ ∏ q ∈ sievePrimes Q R, q ↔ _
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,hpq⟩
    have hq' := (Finset.mem_filter.mp hq).2.1
    rcases (Nat.dvd_prime hq').mp hpq with h|h
    · exact (hp.ne_one h).elim
    · simpa only [h] using hq
  · intro h
    exact ⟨p,h,dvd_refl _⟩

noncomputable def switchDenominator (Q R : ℕ) : ℝ :=
  ∑ d ∈ (sieveProduct Q R).divisors with d ≤ R, ∏ p ∈ d.primeFactors, 1 / ((p:ℝ)-2)

noncomputable def switchRemainder (pool : Finset ℕ) (Q R : ℕ) (M : ℝ) : ℝ :=
  ∑ d ∈ (sieveProduct Q R).divisors with d ≤ R^2, (d.divisors.card : ℝ)^2 *
    |(∑ n ∈ pool, if d ∣ n then (1:ℝ) else 0) - M / (d.totient : ℝ)|

/-- The finite upper sieve on each actual cumulative semiprime count,
with specified modulus, cutoff, model main term and distribution error. -/
theorem switched_tail_explicit {X : ℕ} (v : Window X) (Q c R : ℕ) (high : Bool)
    (M : ℝ) (hR : 1 ≤ R) (hX : R ≤ X) :
    ((if high then (counts v Q c).semiB else (counts v Q c).semiA : ℕ) : ℝ) ≤
      M / switchDenominator Q R + switchRemainder (switchPool v Q c high) Q R M := by
  rw [switchPool_prime_mass]
  have hodd : ¬2 ∣ sieveProduct Q R := by
    intro h
    have hmem := (prime_dvd_sieveProduct Q R Nat.prime_two).mp h
    exact (Finset.mem_filter.mp hmem).2.2.1 rfl
  apply SGOptimized.row_prime_upper_explicit _ _ R (sieveProduct_squarefree Q R) hodd M hR
  intro n hn hp hd
  have hmem := (prime_dvd_sieveProduct Q R hp).mp hd
  have hin := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
  have hr := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  have hl := v.left
  omega

/-- With the finite optimizer and both factor cutoffs fixed, the remaining
upper-bound estimates concern the raw mass and actual discrepancies. -/
theorem upper_from_raw_progressions (v : (X : ℕ) → Window X) (Q c : ℕ)
    (R : ℕ → ℕ) (mass : Bool → ℕ → ℝ)
    (cutoff : ∀ᶠ X in Filter.atTop, 1 ≤ R X ∧ R X ≤ X)
    (main_est : ∀ high, Upper (fun X => scale (v X) Q)
      (fun X => mass high X / switchDenominator Q (R X))
      (4 * Real.log (if high then (11:ℝ)/5 else (181:ℝ)/19)))
    (distribution : ∀ high, Upper (fun X => scale (v X) Q)
      (fun X => switchRemainder (switchPool (v X) Q c high) Q (R X) (mass high X)) 0) :
    Upper (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).Ew) upperCoeff := by
  have tail (high : Bool) :
      Upper (fun X => scale (v X) Q)
        (fun X => ((if high then (counts (v X) Q c).semiB else (counts (v X) Q c).semiA : ℕ) : ℝ))
        (4 * Real.log (if high then (11:ℝ)/5 else (181:ℝ)/19)) := by
    intro ε hε
    have he : 0 < ε/2 := by positivity
    filter_upwards [main_est high _ he, distribution high _ he, cutoff] with X h₁ h₂ hR
    apply (switched_tail_explicit (v X) Q c (R X) high (mass high X) hR.1 hR.2).trans
    linarith
  exact upper_from_switching v Q c (tail false) (tail true)

end SophieGermain

namespace SophieGermain

open Filter Finset Set

/-- Residual factor after multiplying the signed Selberg correction by the
twin-prime Euler factor at a prime dividing the fixed modulus. -/
noncomputable def exceptionalRatio (p : ℕ) : ℝ :=
  if p = 2 then 1/2 else ((p:ℝ) - 2) / (p - 1)

private noncomputable def localCorrection (bad : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ bad then 1 - 1 / (p:ℝ) else ((p:ℝ)-1)^2 / (p * ((p:ℝ)-2))

private noncomputable def allCorrection (bad : Finset ℕ) (p : ℕ) : ℝ :=
  if p.Prime then localCorrection bad p else 1

private noncomputable def finiteRatio (bad : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ bad then exceptionalRatio p else 1

private theorem allCorrection_hasProd (bad : Finset ℕ) (two : 2 ∈ bad) :
    HasProd (allCorrection bad) (∑' n : ℕ, SGUpperLocal.harmonicCorrection bad n) := by
  have h : HasProd (localCorrection bad ∘ (↑) : {p : ℕ | p.Prime} → ℝ)
      (∑' n : ℕ, SGUpperLocal.harmonicCorrection bad n) :=
    SGUpperLocal.selberg_correction_product bad two
  apply (hasProd_subtype_iff_mulIndicator.mp h).congr_fun
  intro k
  by_cases hk : k.Prime <;> simp [allCorrection, Set.mulIndicator, hk]

private theorem partial_general_cancels (bad : Finset ℕ) (two : 2 ∈ bad)
    (primes : ∀ p ∈ bad, Nat.Prime p) (n : ℕ) :
    partialConstant n * (∏ k ∈ range (n+3), allCorrection bad k) =
      ∏ k ∈ range (n+3), finiteRatio bad k := by
  induction n with
  | zero =>
    have h₀ : 0 ∉ bad := fun h => Nat.not_prime_zero (primes 0 h)
    have h₁ : 1 ∉ bad := fun h => Nat.not_prime_one (primes 1 h)
    change partialConstant 0 * (∏ k ∈ range 3, allCorrection bad k) =
      ∏ k ∈ range 3, finiteRatio bad k
    simp only [prod_range_succ, prod_range_zero]
    norm_num [partialConstant, allCorrection, localCorrection,
      finiteRatio, exceptionalRatio, h₀, h₁, two]
  | succ n ih =>
    rw [show n.succ + 3 = (n+3)+1 by omega, prod_range_succ (f := allCorrection bad),
      prod_range_succ (f := finiteRatio bad)]
    change (partialConstant n *
      (if (n+3).Prime then 1 - 1 / ((n:ℝ)+2)^2 else 1)) *
      ((∏ k ∈ range (n+3), allCorrection bad k) * allCorrection bad (n+3)) = _
    rw [mul_mul_mul_comm, ih]
    congr 1
    by_cases hp : (n+3).Prime
    · have hn : 0 ≤ (n:ℝ) := by positivity
      have h₁ : (n:ℝ)+1 ≠ 0 := by linarith
      have h₂ : (n:ℝ)+2 ≠ 0 := by linarith
      have h₃ : (n:ℝ)+3 ≠ 0 := by linarith
      have ht : n+3 ≠ 2 := by omega
      by_cases hb : n+3 ∈ bad <;>
        simp only [allCorrection, hp, if_true, localCorrection, finiteRatio, hb, if_false,
          exceptionalRatio, ht, Nat.cast_add, Nat.cast_ofNat] <;>
        ring_nf <;> field_simp <;> ring
    · have hb : n+3 ∉ bad := fun h => hp (primes _ h)
      simp [hp, hb, allCorrection, finiteRatio]

/-- The signed Euler product for any finite collection of exceptional primes
containing 2, multiplied by the twin constant, has only these finite factors. -/
theorem selberg_correction_finite_normalization (bad : Finset ℕ) (two : 2 ∈ bad)
    (primes : ∀ p ∈ bad, Nat.Prime p) :
    twinConstant * (∑' n : ℕ, SGUpperLocal.harmonicCorrection bad n) =
      ∏ p ∈ bad, exceptionalRatio p := by
  have h₁ := (allCorrection_hasProd bad two).tendsto_prod_nat.comp (tendsto_add_atTop_nat 3)
  have h₂ : HasProd (finiteRatio bad) (∏ p ∈ bad, finiteRatio bad p) :=
    hasProd_prod_of_ne_finset_one (fun p hp => by simp [finiteRatio, hp])
  have h₃ := h₂.tendsto_prod_nat.comp (tendsto_add_atTop_nat 3)
  have hlim := partialConstant_tendsto.mul h₁
  change Tendsto (fun n : ℕ => partialConstant n *
      (∏ p ∈ range (n+3), allCorrection bad p)) atTop _ at hlim
  simp only [partial_general_cancels bad two primes] at hlim
  rw [tendsto_nhds_unique hlim h₃]
  exact Finset.prod_congr rfl fun p hp => by simp [finiteRatio, hp]

/-- At every positive even modulus, twice the twin constant times the
correction sum is the product of the surviving odd local factors. -/
theorem selberg_correction_even_modulus (Q : ℕ) (hQ : Q ≠ 0) (heven : 2 ∣ Q) :
    2 * twinConstant * (∑' n : ℕ, SGUpperLocal.harmonicCorrection Q.primeFactors n) =
      ∏ p ∈ Q.primeFactors.erase 2, ((p:ℝ)-2) / (p-1) := by
  have two : 2 ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hQ⟩
  rw [mul_assoc, selberg_correction_finite_normalization Q.primeFactors two
    (fun _ hp => Nat.prime_of_mem_primeFactors hp),
    ← Finset.mul_prod_erase Q.primeFactors exceptionalRatio two]
  have rat : exceptionalRatio 2 = 1/2 := by norm_num [exceptionalRatio]
  rw [rat, ← mul_assoc, show (2:ℝ) * (1/2) = 1 by norm_num, one_mul]
  exact Finset.prod_congr rfl fun p hp => by
    simp [exceptionalRatio, (Finset.mem_erase.mp hp).1]

end SophieGermain

namespace SGAdmissible
open Finset

def P (c : ℕ) := c*(2*c+1)
def good (q : ℕ) := (range q).filter fun c => (P c).Coprime q
def J (q : ℕ) := (good q).card

private theorem mem_good {c q : ℕ} : c ∈ good q ↔ c < q ∧ (P c).Coprime q := by
  simp [good]

private theorem poly_mod {c d q : ℕ} (h : c ≡ d [MOD q]) : P c ≡ P d [MOD q] :=
  h.mul (((Nat.ModEq.refl (2:ℕ)).mul h).add (Nat.ModEq.refl (1:ℕ)))

private theorem good_mod {c d q : ℕ} (h : c ≡ d [MOD q]) :
    (P c).Coprime q ↔ (P d).Coprime q := by
  simp only [Nat.coprime_iff_gcd_eq_one, (poly_mod h).gcd_eq]

theorem crt_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    J (m*n) = J m * J n := by
  change (good (m*n)).card = (good m).card * (good n).card
  rw [← card_product]
  apply card_bij (fun x _ => (x % m, x % n))
  · intro x hx
    obtain ⟨_,hg⟩ := mem_good.mp hx
    obtain ⟨a,b⟩ := Nat.coprime_mul_iff_right.mp hg
    exact mem_product.mpr ⟨mem_good.mpr ⟨Nat.mod_lt _ hm,(good_mod (Nat.mod_modEq x m)).2 a⟩,
      mem_good.mpr ⟨Nat.mod_lt _ hn,(good_mod (Nat.mod_modEq x n)).2 b⟩⟩
  · intro x hx y hy he
    exact ((Nat.modEq_and_modEq_iff_modEq_mul h).1
      ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩).eq_of_lt_of_lt (mem_good.mp hx).1 (mem_good.mp hy).1
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨ha₁,ha₂⟩ := mem_good.mp ha
    obtain ⟨hb₁,hb₂⟩ := mem_good.mp hb
    let x := Nat.chineseRemainder h a b
    refine ⟨x.val, mem_good.mpr ⟨Nat.chineseRemainder_lt_mul h a b hm.ne' hn.ne',
      Nat.coprime_mul_iff_right.mpr ⟨(good_mod x.prop.1).2 ha₂,(good_mod x.prop.2).2 hb₂⟩⟩, ?_⟩
    apply Prod.ext
    · exact Eq.trans x.prop.1 (Nat.mod_eq_of_lt ha₁)
    · exact Eq.trans x.prop.2 (Nat.mod_eq_of_lt hb₁)

theorem lift_pow (p k : ℕ) (hp : 0 < p) :
    J (p^(k+1)) = J p * p^k := by
  change (good (p^(k+1))).card = (good p).card * p^k
  rw [← card_range (p^k), ← card_product]
  apply card_bij (fun x _ => (x%p, x/p))
  · intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_good.mp hx
    have h := (Nat.coprime_pow_right_iff (Nat.zero_lt_succ k) (P x) p).1 hx₂
    refine mem_product.mpr ⟨mem_good.mpr ⟨Nat.mod_lt _ hp,(good_mod (Nat.mod_modEq x p)).2 h⟩,
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).2 ?_)⟩
    simpa only [pow_succ] using hx₁
  · intro x _ y _ he
    have h₁ : x % p = y % p := congrArg Prod.fst he
    have h₂ : x / p = y / p := congrArg Prod.snd he
    rw [← Nat.mod_add_div x p, ← Nat.mod_add_div y p, h₁, h₂]
  · rintro ⟨r,j⟩ hrj
    obtain ⟨hr,hj⟩ := mem_product.mp hrj
    obtain ⟨hr₁,hr₂⟩ := mem_good.mp hr
    have hj₁ := mem_range.mp hj
    let x := r+p*j
    have hx₁ : x%p=r := by simp [x,Nat.mod_eq_of_lt hr₁]
    have hx₂ : x/p=j := by simp [x,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hr₁]
    have hm : x ≡ r [MOD p] := hx₁.trans (Nat.mod_eq_of_lt hr₁).symm
    refine ⟨x,mem_good.mpr ⟨?_,(Nat.coprime_pow_right_iff (Nat.zero_lt_succ k) (P x) p).2 ((good_mod hm).2 hr₂)⟩,
      Prod.ext hx₁ hx₂⟩
    rw [pow_succ, ← Nat.div_lt_iff_lt_mul hp, hx₂]
    exact hj₁

theorem prime_odd {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) : J p = p-2 := by
  have ho := hp.eq_two_or_odd.resolve_left h₂
  have hpos := hp.pos
  have hh : 0 < p/2 := by have := hp.two_le; omega
  have hl : p/2 < p := by omega
  have sets : good p = ((range p).erase 0).erase (p/2) := by
    ext c
    rw [mem_good]
    simp only [mem_erase,mem_range]
    by_cases hc : c < p
    · have hd₁ : p ∣ c ↔ c=0 := ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hc, by rintro rfl; simp⟩
      have hd₂ : p ∣ 2*c+1 ↔ c=p/2 := by
        constructor
        · intro h
          have := Nat.eq_of_dvd_of_lt_two_mul (by omega : 2*c+1 ≠ 0) h (by omega)
          omega
        · intro h
          have : 2*c+1=p := by omega
          simp [this]
      rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
      simp [P,hp.dvd_mul,hd₁,hd₂,hc,and_comm]
    · simp [hc]
  unfold J
  rw [sets,card_erase_of_mem (mem_erase.mpr ⟨hh.ne',mem_range.mpr hl⟩),
    card_erase_of_mem (mem_range.mpr hpos), card_range]
  omega

noncomputable def ratio (q : ℕ) : ℝ := (J q : ℝ) / q.totient

private noncomputable def localRatio (p : ℕ) : ℝ :=
  if p=2 then 1 else ((p:ℝ)-2)/(p-1)

private theorem ratio_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    ratio (m*n) = ratio m * ratio n := by
  simp only [ratio, crt_mul hm hn h, Nat.totient_mul h, Nat.cast_mul, div_mul_div_comm]

private theorem prime_power_ratio {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ratio (p^(k+1)) = localRatio p := by
  unfold ratio
  rw [lift_pow p k hp.pos, Nat.totient_prime_pow_succ hp k]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp.one_le,Nat.cast_one]
  have h₁ : (p:ℝ)^k ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
  by_cases h₂ : p=2
  · subst p
    rw [show J 2=1 by decide]
    norm_num [localRatio]
  · rw [prime_odd hp h₂, Nat.cast_sub hp.two_le]
    simp only [localRatio, if_neg h₂, Nat.cast_ofNat]
    have h₃ : (p:ℝ)-1≠0 := by
      have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
      linarith
    field_simp

private theorem ratio_prod (q : ℕ) (hq : q ≠ 0) :
    ratio q = ∏ p ∈ q.primeFactors, localRatio p := by
  induction q using Nat.recOnPrimePow with
  | zero => contradiction
  | one => simp [ratio, show J 1=1 by decide]
  | prime_pow_mul a p n hp hpa hn ih =>
    have ha : a ≠ 0 := by intro h; simp [h] at hq
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hpk := pow_ne_zero (k+1) hp.ne_zero
    have hcop : (p^(k+1)).Coprime a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left _
    rw [ratio_mul (Nat.pos_of_ne_zero hpk) (Nat.pos_of_ne_zero ha) hcop,
      prime_power_ratio hp, ih ha, Nat.primeFactors_mul hpk ha,
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp]
    have hnot : p ∉ a.primeFactors := fun h => hpa (Nat.mem_primeFactors.mp h).2.1
    rw [prod_union (disjoint_singleton_left.mpr hnot),prod_singleton]

/-- The exact fraction of reduced residue classes for which 2c+1
also avoids every prime divisor of the modulus. -/
theorem admissible_fraction {q : ℕ} (hq : q ≠ 0) :
    (J q : ℝ) / q.totient =
      ∏ p ∈ q.primeFactors.erase 2, ((p:ℝ)-2)/(p-1) := by
  rw [← ratio,ratio_prod q hq]
  have hdrop : (∏ p ∈ q.primeFactors, localRatio p) =
      ∏ p ∈ q.primeFactors.erase 2, localRatio p := by
    by_cases h : 2 ∈ q.primeFactors
    · simpa [localRatio] using (mul_prod_erase q.primeFactors localRatio h).symm
    · rw [erase_eq_of_notMem h]
  rw [hdrop]
  exact prod_congr rfl fun p hp => if_neg (mem_erase.mp hp).1

end SGAdmissible

namespace SophieGermain

/-- The Selberg coefficient has exactly the normalization used in the
scale of a fixed admissible progression. -/
theorem correction_modulus_normalization (Q : ℕ) (hQ : 0 < Q) (heven : 2 ∣ Q) :
    2 * twinConstant * (∑' n : ℕ, SGUpperLocal.harmonicCorrection Q.primeFactors n) =
      (admissibleClasses Q : ℝ) / (Q.totient : ℝ) := by
  rw [selberg_correction_even_modulus Q hQ.ne' heven]
  exact (SGAdmissible.admissible_fraction hQ.ne').symm

end SophieGermain

namespace SGWeightMatch

open Finset SGUpperLocal

/-- If a squarefree modulus contains exactly the good primes through R,
its finite divisor denominator agrees with the unrestricted summatory
convolution through R. Primes larger than R do not affect the identity. -/
theorem denominator_eq_convolution (bad : Finset ℕ) (two : 2 ∈ bad) (P R : ℕ)
    (sf : Squarefree P)
    (hcarrier : ∀ p : ℕ, p.Prime → p ≤ R → (p ∣ P ↔ p ∉ bad)) :
    (∑ d ∈ P.divisors with d ≤ R, ∏ p ∈ d.primeFactors, 1 / ((p : ℝ)-2)) =
      ∑ d ∈ Finset.Ioc 0 R, (harmonicCorrection bad * invNat) d := by
  classical
  have hset : (P.divisors.filter (fun d => d ≤ R)) =
      (Ioc 0 R).filter (fun d => d ∣ P) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Ioc]
    constructor
    · rintro ⟨⟨hd,_⟩,hr⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero sf.ne_zero),hr⟩,hd⟩
    · rintro ⟨⟨_,hr⟩,hd⟩
      exact ⟨⟨hd,sf.ne_zero⟩,hr⟩
  rw [hset, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨hd0,hdR⟩ := mem_Ioc.mp hd
  rw [selberg_weight_factorization bad two hd0.ne', Nat.prod_factorization_eq_prod_primeFactors]
  by_cases hdiv : d ∣ P
  · rw [if_pos hdiv]
    apply Finset.prod_congr rfl
    intro p hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hg := (hcarrier p hpr ((Nat.le_of_dvd hd0 hpd).trans hdR)).mp (hpd.trans hdiv)
    have hexp := Nat.factorization_eq_one_of_squarefree (sf.squarefree_of_dvd hdiv) hpr hpd
    rw [if_pos ⟨hexp,hg⟩]
  · rw [if_neg hdiv]
    symm
    by_contra hnz
    apply hdiv
    apply (Nat.factorization_le_iff_dvd hd0.ne' sf.ne_zero).mp
    intro p
    by_cases hp : p ∈ d.primeFactors
    · have hfact := Finset.prod_ne_zero_iff.mp hnz p hp
      have hgood : d.factorization p = 1 ∧ p ∉ bad := by
        by_contra hcontra
        rw [if_neg hcontra] at hfact
        exact hfact rfl
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hpP := (hcarrier p hpr ((Nat.le_of_dvd hd0 hpd).trans hdR)).mpr hgood.2
      change d.factorization p ≤ P.factorization p
      rw [hgood.1]
      exact hpr.factorization_pos_of_dvd sf.ne_zero hpP
    · have hzero : d.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      change d.factorization p ≤ P.factorization p
      simp [hzero]

end SGWeightMatch

namespace SophieGermain

/-- The explicit denominator used for the actual switched prime rows. -/
theorem switchDenominator_eq_convolution (Q R : ℕ) (hQ : 0 < Q) (heven : 2 ∣ Q) :
    switchDenominator Q R = ∑ d ∈ Finset.Ioc 0 R,
      (SGUpperLocal.harmonicCorrection Q.primeFactors * SGUpperLocal.invNat) d := by
  have htwo : 2 ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hQ.ne'⟩
  apply SGWeightMatch.denominator_eq_convolution _ htwo _ _ (sieveProduct_squarefree Q R)
  intro p hp hr
  rw [prime_dvd_sieveProduct Q R hp]
  simp only [sievePrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    hr, hp, true_and, Nat.mem_primeFactors_of_ne_zero hQ.ne']
  exact ⟨And.right, fun h => ⟨by rintro rfl; exact h heven,h⟩⟩

/-- The denominator in the finite switched bound has its exact leading
coefficient for every fixed positive even modulus, with a uniform remainder. -/
theorem switchDenominator_log_bound (Q R : ℕ) (hQ : 0 < Q) (heven : 2 ∣ Q) (hR : 0 < R) :
    |switchDenominator Q R -
      (((admissibleClasses Q : ℝ) / Q.totient) / (2*twinConstant)) * Real.log R| ≤
      2 * ∑' n : ℕ, |SGUpperLocal.harmonicCorrection Q.primeFactors n| * Real.log (2 * (n : ℝ)) := by
  have htwo : 2 ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hQ.ne'⟩
  have hpos : 0 < 2*twinConstant := by linarith only [twinConstant_bounds.1]
  have hnorm := correction_modulus_normalization Q hQ heven
  have heq : (∑' n : ℕ, SGUpperLocal.harmonicCorrection Q.primeFactors n) =
      ((admissibleClasses Q : ℝ)/Q.totient)/(2*twinConstant) := by
    apply (eq_div_iff hpos.ne').mpr
    simpa only [mul_comm (2*twinConstant)] using hnorm
  rw [switchDenominator_eq_convolution Q R hQ heven, ← heq]
  exact SGUpperLocal.selberg_denominator_bound _ htwo hR

end SophieGermain

/-! Residue classes and interval counting for the two prime inputs n, 2n+1. -/

namespace SGTwoRoots

open Finset

def Root {d : ℕ} (x : ZMod d) : Prop := x * (2*x + 1) = 0

noncomputable def rho (d : ℕ) : ℕ := Nat.card {x : ZMod d // Root x}

theorem rho_mul {m n : ℕ} (hc : m.Coprime n) : rho (m*n) = rho m * rho n := by
  let e := ZMod.chineseRemainder hc
  have he : ∀ x : ZMod (m*n), Root x ↔ Root (e x).1 ∧ Root (e x).2 := by
    intro x
    unfold Root
    rw [← e.injective.eq_iff, map_zero, map_mul, map_add, map_mul, map_one,
      map_ofNat]
    exact Prod.ext_iff
  let er := (e.toEquiv.subtypeEquiv he).trans Equiv.subtypeProdEquivProd
  exact (Nat.card_congr er).trans (Nat.card_prod _ _)

theorem rho_one : rho 1 = 1 := by
  have hz : ∀ x : ZMod 1, Root x := fun _ => Subsingleton.elim _ _
  unfold rho
  rw [show {x : ZMod 1 // Root x} = {x : ZMod 1 // True} by simp [hz]]
  simp

theorem rho_prime {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) : rho p = 2 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have ht : (2 : ZMod p) ≠ 0 := by
    change ¬ ((2 : ℕ) : ZMod p) = 0
    rw [ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hp.two_le
    omega
  have hset : (univ.filter (fun x : ZMod p => Root x)) = {0,-(2:ZMod p)⁻¹} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Root, mul_eq_zero]
    apply or_congr_right
    constructor
    · intro hx
      apply mul_left_cancel₀ ht
      rw [mul_neg, mul_inv_cancel₀ ht]
      exact eq_neg_of_add_eq_zero_left hx
    · rintro rfl
      rw [mul_neg, mul_inv_cancel₀ ht, neg_add_cancel]
  rw [rho, Nat.card_eq_fintype_card, Fintype.card_subtype, hset]
  simp [ht]

/-- Odd squarefree moduli have exactly two independent choices at every prime. -/
theorem rho_squarefree {d : ℕ} (sf : Squarefree d) (odd : ¬2 ∣ d) :
    rho d = 2 ^ d.primeFactors.card := by
  have hh (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2) :
      rho (∏ p ∈ s, p) = 2^s.card := by
    induction s using Finset.induction with
    | empty => simpa using rho_one
    | insert p s hps ih =>
      have hp := hs p (mem_insert_self _ _)
      have hc : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact (Nat.coprime_primes hp.1 (hs q (mem_insert_of_mem hq)).1).mpr
          (fun he => hps (he ▸ hq))
      rw [prod_insert hps, card_insert_of_notMem hps, rho_mul hc, rho_prime hp.1 hp.2,
        ih (fun q hq => hs q (mem_insert_of_mem hq)), pow_succ, Nat.mul_comm]
  calc
    rho d = rho (∏ p ∈ d.primeFactors, p) := congrArg rho (Nat.prod_primeFactors_of_squarefree sf).symm
    _ = _ := hh _ (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,
      fun he => odd (he ▸ Nat.dvd_of_mem_primeFactors hp)⟩)

private theorem class_discrepancy (A B v d : ℕ) (hAB : A ≤ B) (hd : 0 < d) :
    |(((Ioc A B).filter (fun n => n ≡ v [MOD d])).card : ℝ) -
      ((B-A : ℕ) : ℝ)/d| ≤ 1 := by
  let x : ℚ := ((A : ℚ) - v)/d
  let y : ℚ := ((B : ℚ) - v)/d
  have hx : x ≤ y := by
    dsimp [x,y]
    gcongr
  have hcard := Nat.Ioc_filter_modEq_card A B hd v
  change (((Ioc A B).filter (fun n => n ≡ v [MOD d])).card : ℤ) =
    max (⌊y⌋ - ⌊x⌋) 0 at hcard
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hx))] at hcard
  have hc : ((((Ioc A B).filter (fun n => n ≡ v [MOD d])).card : ℕ) : ℚ) =
      (⌊y⌋ : ℚ) - (⌊x⌋ : ℚ) := by exact_mod_cast hcard
  have hh : ((B-A : ℕ) : ℚ)/d = y-x := by
    rw [Nat.cast_sub hAB]
    dsimp [x,y]
    ring
  have hr : |(((Ioc A B).filter (fun n => n ≡ v [MOD d])).card : ℚ) -
      ((B-A : ℕ) : ℚ)/d| ≤ 1 := by
    rw [hc,hh,abs_le]
    constructor <;> linarith [Int.floor_le x,Int.floor_le y,
      Int.lt_floor_add_one x, Int.lt_floor_add_one y]
  have he := (Rat.cast_le (K := ℝ)).2 hr
  simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_one] using he

/-- Discrepancy on any natural interval, with no assumptions on d apart from
positivity. Each residue class contributes an error of magnitude at most one. -/
theorem interval_discrepancy (A B d : ℕ) (hAB : A ≤ B) (hd : 0 < d) :
    |(((Ioc A B).filter (fun n => d ∣ n*(2*n+1))).card : ℝ) -
      (rho d : ℝ) * ((B-A : ℕ) : ℝ)/d| ≤ rho d := by
  classical
  letI : NeZero d := ⟨hd.ne'⟩
  let roots : Finset (ZMod d) := univ.filter Root
  let c (v : ZMod d) : ℝ := (((Ioc A B).filter (fun n => n ≡ v.val [MOD d])).card : ℝ)
  let L : ℝ := ((B-A : ℕ) : ℝ)/d
  have hrho : roots.card = rho d := by
    rw [rho,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have heq (n : ℕ) (v : ZMod d) : n ≡ v.val [MOD d] ↔ (n : ZMod d) = v := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  have pol (n : ℕ) : Root (n : ZMod d) ↔ d ∣ n*(2*n+1) := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [Root]
  have hsplit : (((Ioc A B).filter (fun n => d ∣ n*(2*n+1))).card : ℝ) =
      ∑ v ∈ roots, c v := by
    calc
      _ = ∑ n ∈ Ioc A B, (if d ∣ n*(2*n+1) then (1:ℝ) else 0) := by
        rw [← Finset.sum_filter]; simp
      _ = ∑ n ∈ Ioc A B, ∑ v ∈ roots, if (n : ZMod d) = v then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro n _
        simp [roots,pol]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        simp only [c, ← heq]
        rw [← Finset.sum_filter]; simp
  have hl : (rho d : ℝ) * ((B-A : ℕ) : ℝ)/d = ∑ _v ∈ roots, L := by
    simp [L,hrho,mul_div_assoc]
  rw [hsplit,hl,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ roots, |c v-L| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ roots, (1:ℝ) := Finset.sum_le_sum fun v _ => class_discrepancy A B v.val d hAB hd
    _ = _ := by simp [hrho]

theorem squarefree_discrepancy (A B d : ℕ) (hAB : A ≤ B)
    (sf : Squarefree d) (odd : ¬2 ∣ d) :
    |(((Ioc A B).filter (fun n => d ∣ n*(2*n+1))).card : ℝ) -
      (2:ℝ)^d.primeFactors.card * ((B-A : ℕ) : ℝ)/d| ≤ 2^d.primeFactors.card := by
  simpa [rho_squarefree sf odd] using interval_discrepancy A B d hAB
    (Nat.pos_of_ne_zero sf.ne_zero)

theorem rho_le (d : ℕ) (hd : 0 < d) : rho d ≤ d := by
  classical
  letI : NeZero d := ⟨hd.ne'⟩
  rw [rho,Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_le _).trans_eq (ZMod.card d)

/-- With Selberg weights bounded by one, the divisor-square envelope loses
at most the eighth power of the cutoff for the interval polynomial sequence. -/
theorem interval_total_error (A B R : ℕ) (hAB : A ≤ B) (s : Finset ℕ)
    (hs : s ⊆ Ioc 0 (R^2)) :
    (∑ d ∈ s, (d.divisors.card : ℝ)^2 *
      |(((Ioc A B).filter (fun n => d ∣ n*(2*n+1))).card : ℝ) -
      (rho d : ℝ) * ((B-A : ℕ) : ℝ)/d|) ≤ (R : ℝ)^8 := by
  have hcard : (s.card : ℝ) ≤ (R:ℝ)^2 := by
    exact_mod_cast (by simpa using card_le_card hs : s.card ≤ R^2)
  calc
    _ ≤ ∑ _d ∈ s, ((R : ℝ)^2)^3 := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hd0,hdR⟩ := mem_Ioc.mp (hs hd)
      have h1 : (d.divisors.card : ℝ) ≤ (R:ℝ)^2 := by
        exact_mod_cast (Nat.card_divisors_le_self d).trans hdR
      have h2 : (rho d : ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast (rho_le d hd0).trans hdR
      rw [pow_succ _ 2]
      exact mul_le_mul (by gcongr) ((interval_discrepancy A B d hAB hd0).trans h2)
        (abs_nonneg _) (sq_nonneg _)
    _ = (s.card : ℝ) * ((R:ℝ)^2)^3 := by simp
    _ ≤ (R:ℝ)^2 * ((R:ℝ)^2)^3 := by gcongr
    _ = _ := by ring

end SGTwoRoots

namespace SGOddHarmonic

open Finset

def oddSq (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun d => Odd d ∧ Squarefree d)

private def reconstruct (w : ℕ × ℕ × ℕ) : ℕ := w.1 * w.2.1 ^ 2 * w.2.2

private theorem cover (N : ℕ) :
    Icc 1 N ⊆ (({1,2} : Finset ℕ) ×ˢ (Icc 1 N ×ˢ oddSq N)).image reconstruct := by
  intro n hn
  obtain ⟨hn₀,hn₁⟩ := mem_Icc.mp hn
  obtain ⟨a,b,ha,hb,hab,hs⟩ := Nat.sq_mul_squarefree_of_pos hn₀
  have haN : a ≤ N := (Nat.le_of_dvd hn₀ (by rw [← hab]; exact dvd_mul_left _ _)).trans hn₁
  have hbdiv : b ∣ n := ⟨b*a, by rw [← hab]; ring⟩
  have hbN : b ≤ N := (Nat.le_of_dvd hn₀ hbdiv).trans hn₁
  by_cases ho : Odd a
  · refine mem_image.mpr ⟨(1,b,a), ?_, ?_⟩
    · simp [oddSq, haN, hbN, ho, hs]
      exact ⟨hb, ha⟩
    · simpa [reconstruct] using hab
  · have he : Even a := Nat.not_odd_iff_even.mp ho
    obtain ⟨d, hd⟩ := he
    have hda : a = 2*d := by omega
    have hd₀ : 0 < d := by omega
    have hdN : d ≤ N := by omega
    have hdS : Squarefree d := hs.squarefree_of_dvd (by rw [hda]; exact dvd_mul_left _ _)
    have hdO : Odd d := by
      rw [Nat.odd_iff]
      have h₄ := (Nat.squarefree_iff_prime_squarefree.mp hs) 2 Nat.prime_two
      omega
    refine mem_image.mpr ⟨(2,b,d), ?_, ?_⟩
    · simp [oddSq, hdN, hbN, hdO, hdS]
      exact ⟨hb, hd₀⟩
    · change 2*b^2*d = n
      rw [← hab, hda]
      ring

private theorem inv_squares_le (N : ℕ) : (∑ b ∈ Icc 1 N, ((b:ℝ)^2)⁻¹) ≤ 2 := by
  have h (k : ℕ) : (∑ b ∈ Icc 1 (k+1), ((b:ℝ)^2)⁻¹) ≤ 2 - ((k:ℝ)+1)⁻¹ := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega)]
      push_cast
      have hx : 0 < (k:ℝ)+1 := by positivity
      have hy : 0 < (k:ℝ)+1+1 := by positivity
      have hstep : (((k:ℝ)+1+1)^2)⁻¹ ≤ ((k:ℝ)+1)⁻¹ - ((k:ℝ)+1+1)⁻¹ := by
        field_simp
        ring_nf
        all_goals nlinarith
      linarith
  cases N with
  | zero => norm_num
  | succ k =>
    exact (h k).trans (sub_le_self _ (by positivity))

/-- Every integer up to N has a representation ε b² d where ε is 1 or 2
and d is odd and squarefree. Summing reciprocals gives the factor 3. -/
theorem log_le_three_odd_squarefree_harmonic (N : ℕ) :
    Real.log ((N:ℝ)+1) ≤ 3 * (∑ d ∈ oddSq N, (d:ℝ)⁻¹) := by
  have hmain : (∑ n ∈ Icc 1 N, (n:ℝ)⁻¹) ≤
      ∑ w ∈ ({1,2} : Finset ℕ) ×ˢ (Icc 1 N ×ˢ oddSq N), ((reconstruct w:ℕ):ℝ)⁻¹ :=
    (sum_le_sum_of_subset_of_nonneg (cover N) (by intros; positivity)).trans
      (sum_image_le_of_nonneg (by intros; positivity))
  let S : ℝ := ∑ d ∈ oddSq N, (d:ℝ)⁻¹
  let B : ℝ := ∑ b ∈ Icc 1 N, ((b:ℝ)^2)⁻¹
  have hS : 0 ≤ S := sum_nonneg (by intros; positivity)
  have hsum (e : ℕ) : (∑ w ∈ Icc 1 N ×ˢ oddSq N, ((reconstruct (e,w):ℕ):ℝ)⁻¹)
      = (e:ℝ)⁻¹ * B * S := by
    rw [sum_product]
    simp only [reconstruct, Nat.cast_mul, Nat.cast_pow, mul_inv_rev, ← Finset.sum_mul,
      ← Finset.mul_sum]
    dsimp [S, B]
    ring
  rw [sum_product] at hmain
  simp only [sum_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)), sum_singleton, hsum,
    Nat.cast_one, inv_one, one_mul, Nat.cast_ofNat] at hmain
  have hH := log_add_one_le_harmonic N
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hH
  simp only [Nat.cast_add, Nat.cast_one, Rat.cast_inv, Rat.cast_natCast] at hH
  have hB := mul_le_mul_of_nonneg_right (inv_squares_le N) hS
  change B*S ≤ 2*S at hB
  change _ ≤ 3*S
  linarith

end SGOddHarmonic

namespace SGDyadicCutoff

/-- An explicit integer cutoff for a window of length `h`. The two
denominator losses and the finite sieve error are bounded together. -/
theorem exists_integer_cutoff {h X : ℕ} (hh : 2 ≤ h) (hX : h ≤ X) :
    ∃ T : ℕ, 1 ≤ T ∧ T^2 ≤ X ∧ (T^2)^200 < (4*X+1)^19 ∧
      9*(h:ℝ)/(Real.log ((T:ℝ)+1))^2 + (((T^2:ℕ):ℝ))^8 ≤
        9232*(h:ℝ)/(Real.log (h:ℝ))^2 := by
  let u : ℝ := (h:ℝ)^(1/32:ℝ)
  let T : ℕ := ⌊u⌋₊
  have hr : (1:ℝ) < h := by exact_mod_cast (show 1 < h by omega)
  have hhpos : 0 < (h:ℝ) := by linarith
  have hu : 1 ≤ u := Real.one_le_rpow hr.le (by norm_num)
  have hup : 0 < u := by linarith
  have hT : 1 ≤ T := (Nat.one_le_floor_iff u).mpr hu
  have Tle : (T:ℝ) ≤ u := Nat.floor_le hup.le
  have Ult : u < (T:ℝ)+1 := Nat.lt_floor_add_one _
  have hpower : u^32 = (h:ℝ) := by
    dsimp [u]
    rw [← Real.rpow_mul_natCast hhpos.le]
    norm_num
  have hT32 : T^32 ≤ h := by
    exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg T) Tle 32).trans hpower.le
  have hT2 : T^2 ≤ X := (Nat.pow_le_pow_right hT (by decide : 2 ≤ 32)).trans
    (hT32.trans hX)
  have hcap : (T^2)^200 < (4*X+1)^19 := by
    set_option exponentiation.threshold 512 in
    calc
      (T^2)^200 = T^400 := by rw [← pow_mul]
      _ ≤ T^(32*13) := Nat.pow_le_pow_right hT (by decide)
      _ = (T^32)^13 := pow_mul _ _ _
      _ ≤ h^13 := Nat.pow_le_pow_left hT32 _
      _ ≤ h^19 := Nat.pow_le_pow_right (by omega) (by decide)
      _ < (4*X+1)^19 := Nat.pow_lt_pow_left (by omega) (by decide)
  refine ⟨T, hT, hT2, hcap, ?_⟩
  have hlog : 0 < Real.log (h:ℝ) := Real.log_pos hr
  have hlT : 0 < Real.log ((T:ℝ)+1) := Real.log_pos (by
    have : (1:ℝ) ≤ T := by exact_mod_cast hT
    linarith)
  have hlu : Real.log u = (1/32:ℝ)*Real.log h := Real.log_rpow hhpos _
  have hlr : Real.log (h:ℝ) ≤ 32*Real.log ((T:ℝ)+1) := by
    linarith only [Real.log_le_log hup Ult.le, hlu]
  have hsq := pow_le_pow_left₀ hlog.le hlr 2
  have main : 9*(h:ℝ)/(Real.log ((T:ℝ)+1))^2 ≤ 9216*(h:ℝ)/(Real.log h)^2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hlT) (sq_pos_of_pos hlog)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hsq hhpos.le]
  have hl8 := Real.log_le_sub_one_of_pos (pow_pos hup 8)
  rw [Real.log_pow, hlu] at hl8
  have hroot : Real.log (h:ℝ) ≤ 4*u^8 := by linarith
  have hroot2 := pow_le_pow_left₀ hlog.le hroot 2
  have t16 := pow_le_pow_left₀ (Nat.cast_nonneg T) Tle 16
  have rem : (((T^2:ℕ):ℝ))^8 ≤ 16*(h:ℝ)/(Real.log h)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hlog)).mpr
    push_cast
    rw [← pow_mul]
    calc
      (T:ℝ)^(2*8) * (Real.log (h:ℝ))^2 ≤ u^16 * (4*u^8)^2 :=
        mul_le_mul t16 hroot2 (sq_nonneg _) (by positivity)
      _ = 16*(h:ℝ) := by rw [← hpower]; ring
  exact (add_le_add main rem).trans_eq (by ring)

end SGDyadicCutoff

namespace SGTwoDenom

open Finset
noncomputable section

private def reciprocal (n : ℕ) : ℝ := 1 / (n : ℝ)
private def localWeight (p : ℕ) : ℝ := 2*reciprocal p+(reciprocal p)^2
private def factorWeight := ArithmeticFunction.prodPrimeFactors localWeight

private theorem full_lcm_sum (w : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, BoundingSieve.lambdaSquared w d = (∑ a ∈ n.divisors, w a)^2 := by
  have fiber (d : ℕ) (hd : d ∈ n.divisors) :
      BoundingSieve.lambdaSquared w d =
      ∑ a ∈ n.divisors, ∑ b ∈ n.divisors,
        if d = a.lcm b then w a * w b else 0 := by
    have sub := Nat.divisors_filter_dvd_of_dvd hn (Nat.dvd_of_mem_divisors hd)
    unfold BoundingSieve.lambdaSquared
    rw [← sub]
    simp_rw [Finset.sum_filter, Finset.ite_sum_zero, ← ite_and]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    by_cases h : d = a.lcm b
    · subst d
      simp [Nat.dvd_lcm_left, Nat.dvd_lcm_right]
    · simp [h]
  calc
    _ = ∑ d ∈ n.divisors, ∑ a ∈ n.divisors, ∑ b ∈ n.divisors,
      if d = a.lcm b then w a*w b else 0 := sum_congr rfl fiber
    _ = (∑ a ∈ n.divisors, w a)^2 := by
      rw [sum_comm, sq, sum_mul]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro b hb
      apply sum_ite_eq_of_mem'
      exact Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha)
        (Nat.dvd_of_mem_divisors hb), hn⟩

private theorem weight_sum {n : ℕ} (hs : Squarefree n) :
    ∑ d ∈ n.divisors, factorWeight d = (∑ a ∈ n.divisors, reciprocal a)^2 := by
  have h1 := (ArithmeticFunction.IsMultiplicative.prodPrimeFactors localWeight).prodPrimeFactors_one_add_of_squarefree hs
  have h2 := SGUpperLocal.invNat_multiplicative.prodPrimeFactors_one_add_of_squarefree hs
  change (∏ p ∈ n.primeFactors, (1+factorWeight p)) = ∑ d ∈ n.divisors, factorWeight d at h1
  rw [← h1]
  have sum_eq : (∑ a ∈ n.divisors, reciprocal a) = ∏ p ∈ n.primeFactors, (1 + reciprocal p) := by
    simpa only [reciprocal, SGUpperLocal.invNat, ArithmeticFunction.coe_mk, one_div] using h2.symm
  rw [sum_eq, ← Finset.prod_pow]
  apply prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  simp [factorWeight, ArithmeticFunction.prodPrimeFactors_apply hprime.ne_zero,
    hprime.primeFactors, localWeight]
  ring

private theorem lcm_weight {d : ℕ} (hd : Squarefree d) :
    BoundingSieve.lambdaSquared reciprocal d = factorWeight d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have both := (full_lcm_sum reciprocal hd.ne_zero).trans (weight_sum hd).symm
    have mem := Nat.mem_divisors_self d hd.ne_zero
    have sub : ∑ u ∈ d.divisors.erase d, BoundingSieve.lambdaSquared reciprocal u =
        ∑ u ∈ d.divisors.erase d, factorWeight u := by
      apply sum_congr rfl
      intro u hu
      obtain ⟨hne,hum⟩ := mem_erase.mp hu
      have hud := Nat.dvd_of_mem_divisors hum
      exact ih u (lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) hud) hne)
        (hd.squarefree_of_dvd hud)
    linarith only [both, sub, sum_erase_add d.divisors (BoundingSieve.lambdaSquared reciprocal) mem,
      sum_erase_add d.divisors (fun u => factorWeight u) mem]

/-- Every pair of small odd squarefree divisors fits in one lcm through T².
The exact lcm fiber factor at p is 2/p+1/p², below the two-root sieve weight. -/
theorem denominator_dominates_square (P T R : ℕ) (sf : Squarefree P) (oddP : ¬2 ∣ P)
    (hR : T^2 ≤ R) :
    (∑ d ∈ P.divisors with d ≤ T, 1/(d:ℝ))^2 ≤
      ∑ d ∈ P.divisors with d ≤ R, ∏ p ∈ d.primeFactors, 2/((p:ℝ)-2) := by
  let small := P.divisors.filter (fun d => d ≤ T)
  let big := P.divisors.filter (fun d => d ≤ R)
  let pairs := small ×ˢ small
  let f := fun q : ℕ × ℕ => q.1.lcm q.2
  let w := fun q : ℕ × ℕ => reciprocal q.1 * reciprocal q.2
  have maps : ∀ q ∈ pairs, f q ∈ big := by
    intro q hq
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hq
    obtain ⟨ha',hat⟩ := mem_filter.mp ha
    obtain ⟨hb',hbt⟩ := mem_filter.mp hb
    apply mem_filter.mpr
    exact ⟨Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha')
      (Nat.dvd_of_mem_divisors hb'),sf.ne_zero⟩,
      ((Nat.lcm_le_mul (Nat.pos_of_mem_divisors ha') (Nat.pos_of_mem_divisors hb')).trans
        ((Nat.mul_le_mul hat hbt).trans (by simpa only [sq] using hR)))⟩
  change (∑ d ∈ small, reciprocal d)^2 ≤ ∑ d ∈ big, _
  calc
    _ = ∑ q ∈ pairs, w q := by
      simp only [pairs,w,Finset.sum_product,sq,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ d ∈ big, ∑ q ∈ pairs with f q = d, w q := (sum_fiberwise_of_maps_to maps w).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      have hd' := (mem_filter.mp hd).1
      have hd0 := (Nat.mem_divisors.mp hd').2
      have hdP := Nat.dvd_of_mem_divisors hd'
      have hsf := sf.squarefree_of_dvd hdP
      let large := (d.divisors ×ˢ d.divisors).filter (fun q => f q = d)
      have sub : (pairs.filter (fun q => f q = d)) ⊆ large := by
        intro q hq
        have eq := (mem_filter.mp hq).2
        exact mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr
          ⟨eq ▸ Nat.dvd_lcm_left _ _,hsf.ne_zero⟩, Nat.mem_divisors.mpr
          ⟨eq ▸ Nat.dvd_lcm_right _ _,hsf.ne_zero⟩⟩,eq⟩
      calc
        _ ≤ ∑ q ∈ large, w q := sum_le_sum_of_subset_of_nonneg sub
          (fun q _ _ => by dsimp [w,reciprocal]; positivity)
        _ = BoundingSieve.lambdaSquared reciprocal d := by
          simp only [large,Finset.sum_filter,Finset.sum_product,BoundingSieve.lambdaSquared,f,w,eq_comm]
        _ = factorWeight d := lcm_weight hsf
        _ ≤ _ := by
          rw [factorWeight, ArithmeticFunction.prodPrimeFactors_apply hsf.ne_zero]
          apply prod_le_prod (fun p hp => by unfold localWeight reciprocal; positivity)
          intro p hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hn : p ≠ 2 := fun h => oddP (h ▸ (Nat.dvd_of_mem_primeFactors hp).trans hdP)
          have hp3 : 3 ≤ p := by have := hpr.two_le; omega
          have hpR : (3:ℝ) ≤ p := by exact_mod_cast hp3
          have hpos : 0 < (p:ℝ)-2 := by linarith
          have ppos : 0 < (p:ℝ) := by linarith
          unfold localWeight reciprocal
          field_simp
          nlinarith

end
end SGTwoDenom

/-! An elementary Selberg upper sieve on the two inputs m and 2m+1. -/

namespace SGTwoSieve

open Finset MathlibNt.SieveTheory.LiuWeight

def pairProduct (m : ℕ) : ℕ := m * (2*m+1)

theorem pairProduct_injective : Function.Injective pairProduct := by
  apply StrictMono.injective
  intro a b hab
  unfold pairProduct
  exact (Nat.mul_lt_mul_of_pos_right hab (by omega : 0 < 2*a+1)).trans_le
    (Nat.mul_le_mul_left b (by omega))

noncomputable def density : ArithmeticFunction ℝ :=
  ⟨fun d => (2:ℝ)^d.primeFactors.card / d, by simp⟩

private theorem density_mult : density.IsMultiplicative := by
  constructor
  · simp [density]
  · intro m n hc
    change (2:ℝ)^(m*n).primeFactors.card / (m*n : ℕ) = _
    rw [hc.primeFactors_mul, Finset.card_union_of_disjoint hc.disjoint_primeFactors,
      pow_add, Nat.cast_mul]
    change _ = ((2:ℝ)^m.primeFactors.card / m) * (2^n.primeFactors.card / n)
    ring

private theorem prime_density {p : ℕ} (hp : p.Prime) :
    density p = 2/(p : ℝ) := by
  simp [density, hp.primeFactors]

noncomputable def model (inputs : Finset ℕ) (P : ℕ) (sf : Squarefree P)
    (odd : ¬2 ∣ P) : BoundingSieve where
  support := inputs.image pairProduct
  prodPrimes := P
  prodPrimes_squarefree := sf
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := inputs.card
  nu := density
  nu_mult := density_mult
  nu_pos_of_prime := by
    intro p hp _
    rw [prime_density hp]
    exact div_pos (by norm_num) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hd
    have hn : p ≠ 2 := fun he => odd (he ▸ hd)
    have h3 : 2 < p := by have := hp.two_le; omega
    rw [prime_density hp]
    exact (div_lt_one (by exact_mod_cast hp.pos)).2 (by exact_mod_cast h3)

noncomputable def denominator (P R : ℕ) : ℝ :=
  ∑ d ∈ P.divisors with d ≤ R, ∏ p ∈ d.primeFactors, 2 / ((p:ℝ) - 2)

theorem model_denominator (inputs : Finset ℕ) (P R : ℕ) (sf : Squarefree P)
    (odd : ¬2 ∣ P) :
    truncatedSelbergDenominator (model inputs P sf odd) R = denominator P R := by
  let S := model inputs P sf odd
  apply Finset.sum_congr rfl
  intro d hd
  have hdiv : d ∣ P := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  change S.selbergTerms d = _
  rw [BoundingSieve.selbergTerms_apply, ← S.prod_primeFactors_nu hdiv,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hn : p ≠ 2 := fun he => odd (he ▸ (Nat.dvd_of_mem_primeFactors hp).trans hdiv)
  have h3 : (2:ℝ) < p := by
    exact_mod_cast (show 2 < p by have := hpr.two_le; omega)
  change density p * (1 - density p)⁻¹ = _
  rw [prime_density hpr]
  have hform : 1 - 2/(p:ℝ) = (p-2)/p := by
    field_simp [show (p:ℝ) ≠ 0 by linarith]
  rw [hform]
  field_simp [show (p:ℝ) ≠ 0 by linarith, show (p:ℝ)-2 ≠ 0 by linarith]

/-- Below the squared cutoff, one modulus contributes at most R⁶ and there
are at most R² positive moduli. -/
theorem error_upper {P R : ℕ} (w err : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1)
    (hs : ∀ n, w n ≠ 0 → n ≤ R) (herr : ∀ d ∈ P.divisors, |err d| ≤ d) :
    ∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared w d| * |err d| ≤ (R:ℝ)^8 := by
  let K := P.divisors.filter (fun d => d ≤ R^2)
  have hK : K ⊆ Finset.Icc 1 (R^2) := by
    intro d hd
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm,hl⟩
  have hcard : K.card ≤ R^2 := by simpa using Finset.card_le_card hK
  calc
    _ ≤ ∑ d ∈ K, (R:ℝ)^6 := by
      rw [show (∑ d ∈ K, (R:ℝ)^6) =
        ∑ d ∈ P.divisors, if d ≤ R^2 then (R:ℝ)^6 else 0 from Finset.sum_filter ..]
      apply Finset.sum_le_sum
      intro d hd
      have hl := SGOptimized.lambdaSquared_envelope w (R := R) (d := d) hw hs
      split_ifs at hl ⊢ with h
      · have hc : (d.divisors.card : ℝ) ≤ (R:ℝ)^2 := by
          exact_mod_cast (Nat.card_divisors_le_self d).trans h
        have he : |err d| ≤ (R:ℝ)^2 := (herr d hd).trans (by exact_mod_cast h)
        calc
          _ ≤ ((R:ℝ)^2)^2 * (R:ℝ)^2 := by
            apply mul_le_mul (hl.trans _) he (abs_nonneg _) (by positivity)
            exact pow_le_pow_left₀ (by positivity) hc 2
          _ = _ := by ring
      · exact mul_nonpos_of_nonpos_of_nonneg hl (abs_nonneg _)
    _ = (K.card:ℝ) * (R:ℝ)^6 := by simp
    _ ≤ (R:ℝ)^2 * R^6 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hcard
    _ = _ := by ring

/-- Rescaling the discrepancy allows the sieve to count subsets selected by a character condition. -/
theorem error_upper_scaled {P R : ℕ} (w err : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (hw : ∀ n, |w n| ≤ 1) (hs : ∀ n, w n ≠ 0 → n ≤ R)
    (herr : ∀ d ∈ P.divisors, |err d| ≤ C*d) :
    ∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared w d| * |err d| ≤ C*(R:ℝ)^8 := by
  have h := error_upper w (fun d => err d/C) hw hs (P := P) (fun d hd => by
    rw [abs_div,abs_of_pos hC,div_le_iff₀ hC,mul_comm]
    exact herr d hd)
  simp only [abs_div,abs_of_pos hC,← mul_div_assoc] at h
  rw [← Finset.sum_div] at h
  simpa only [mul_comm C] using (div_le_iff₀ hC).mp h

/-- The count of arbitrary inputs surviving the two-form sieve, with a prescribed divisor error. -/
theorem survivor_upper_scaled (inputs : Finset ℕ) (P R : ℕ) (sf : Squarefree P)
    (odd : ¬2 ∣ P) (hR : 1 ≤ R) (C : ℝ) (hC : 0 < C)
    (discrepancy : ∀ d ∈ P.divisors,
      |(((inputs.filter fun m => d ∣ pairProduct m).card : ℝ)) -
        (2:ℝ)^d.primeFactors.card / d * inputs.card| ≤ C*d) :
    ((inputs.filter fun m => P.Coprime (pairProduct m)).card : ℝ) ≤
      inputs.card / denominator P R + C*(R:ℝ)^8 := by
  let S := model inputs P sf odd
  obtain ⟨w,_,hw,hs,_,hbound⟩ := SGOptimized.finite_upper S hR
  have hcop : S.siftedSum = ((inputs.filter fun m => P.Coprime (pairProduct m)).card : ℝ) := by
    change (∑ n ∈ inputs.image pairProduct, if P.Coprime n then (1:ℝ) else 0) = _
    rw [Finset.sum_image pairProduct_injective.injOn, ← Finset.sum_filter]
    simp
  have herr : ∀ d ∈ P.divisors, |S.rem d| ≤ C*d := by
    intro d hd
    change |(∑ n ∈ inputs.image pairProduct, if d ∣ n then (1:ℝ) else 0) -
      (2:ℝ)^d.primeFactors.card / d * inputs.card| ≤ C*d
    rw [Finset.sum_image pairProduct_injective.injOn, ← Finset.sum_filter]
    simpa using discrepancy d hd
  have hb := error_upper_scaled (P := P) (R := R) w S.rem C hC hw (fun n h => (hs n h).2) herr
  change S.errSum (BoundingSieve.lambdaSquared w) ≤ C*(R:ℝ)^8 at hb
  rw [model_denominator] at hbound
  rw [← hcop]
  exact hbound.trans (add_le_add_right hb _)

theorem survivor_upper (inputs : Finset ℕ) (P R : ℕ) (sf : Squarefree P)
    (odd : ¬2 ∣ P) (hR : 1 ≤ R)
    (discrepancy : ∀ d ∈ P.divisors,
      |(((inputs.filter fun m => d ∣ pairProduct m).card : ℝ)) -
        (2:ℝ)^d.primeFactors.card / d * inputs.card| ≤ d) :
    ((inputs.filter fun m => P.Coprime (pairProduct m)).card : ℝ) ≤
      inputs.card / denominator P R + (R:ℝ)^8 := by
  simpa using survivor_upper_scaled inputs P R sf odd hR 1 (by norm_num)
    (fun d hd => by simpa using discrepancy d hd)

open SophieGermain

/-- All integer inputs in (A,B] surviving the odd primes up to R. -/
theorem interval_survivor_upper (A B R : ℕ) (hAB : A ≤ B) (hR : 1 ≤ R) :
    (((Ioc A B).filter fun m => (sieveProduct 2 R).Coprime (m*(2*m+1))).card : ℝ) ≤
      ((B-A : ℕ):ℝ) / denominator (sieveProduct 2 R) R + (R:ℝ)^8 := by
  let P := sieveProduct 2 R
  have sf : Squarefree P := sieveProduct_squarefree 2 R
  have odd : ¬2 ∣ P := by
    intro hd
    exact (Finset.mem_filter.mp ((prime_dvd_sieveProduct 2 R Nat.prime_two).mp hd)).2.2.1 rfl
  have herr (d : ℕ) (hd : d ∈ P.divisors) :
      |((((Ioc A B).filter fun m => d ∣ pairProduct m).card : ℝ)) -
        (2:ℝ)^d.primeFactors.card / d * (Ioc A B).card| ≤ d := by
    have dvd := (Nat.mem_divisors.mp hd).1
    have sdf := sf.squarefree_of_dvd dvd
    have od : ¬2 ∣ d := fun h => odd (h.trans dvd)
    have hcount : (2:ℝ)^d.primeFactors.card ≤ d := by
      exact_mod_cast ((SGTwoRoots.rho_squarefree sdf od) ▸
        SGTwoRoots.rho_le d (Nat.pos_of_mem_divisors hd))
    rw [Nat.card_Ioc]
    simpa only [pairProduct,div_mul_eq_mul_div] using
      (SGTwoRoots.squarefree_discrepancy A B d hAB sdf od).trans hcount
  simpa only [Nat.card_Ioc,pairProduct] using survivor_upper (Ioc A B) P R sf odd hR herr

/-- An actual prime pair in (A,B] survives when R ≤ A. -/
theorem interval_prime_pair_upper (A B R : ℕ) (hAB : A ≤ B) (hR : 1 ≤ R) (hRA : R ≤ A) :
    (((Ioc A B).filter fun m => m.Prime ∧ (2*m+1).Prime).card : ℝ) ≤
      ((B-A : ℕ):ℝ) / denominator (sieveProduct 2 R) R + (R:ℝ)^8 := by
  have good (p : ℕ) (hp : p.Prime) (hl : R < p) : (sieveProduct 2 R).Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hm := (prime_dvd_sieveProduct 2 R hp).mp hd
    have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    omega
  apply le_trans _ (interval_survivor_upper A B R hAB hR)
  exact_mod_cast Finset.card_le_card (show
    ((Ioc A B).filter fun m => m.Prime ∧ (2*m+1).Prime) ⊆
      (Ioc A B).filter (fun m => (sieveProduct 2 R).Coprime (m*(2*m+1))) by
    intro m hm
    obtain ⟨hi,hp,hq⟩ := Finset.mem_filter.mp hm
    have hl := (Finset.mem_Ioc.mp hi).1
    exact Finset.mem_filter.mpr ⟨hi, (good _ hp (by omega)).mul_right (good _ hq (by omega))⟩)

end SGTwoSieve

namespace SGTwoSurvives

open Finset SophieGermain

/-- Count of all polynomial inputs surviving the chosen odd prime divisors. -/
def survivors {X : ℕ} (v : Window X) (R : ℕ) : Finset ℕ :=
  (Ioc v.lo v.hi).filter (fun n => (sieveProduct 2 R).Coprime (n*(2*n+1)))

private theorem small_prime {R p : ℕ} (hp : p.Prime) (hd : p ∣ sieveProduct 2 R) :
    p ≤ R := by
  have hm := (prime_dvd_sieveProduct 2 R hp).mp hd
  exact Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hm).1)

/-- Every genuine pair in the raw interval survives even without the
roughness comparison, since both prime inputs exceed the sieve cutoff. -/
theorem genuine_survives {X R n : ℕ} (v : Window X) (hRX : R ≤ X)
    (hi : n ∈ Ioc v.lo v.hi) (hp : n.Prime) (hq : (2*n+1).Prime) :
    n ∈ survivors v R := by
  apply mem_filter.mpr
  refine ⟨hi, Nat.coprime_of_dvd ?_⟩
  intro p hpr hd hf
  have hsmall := small_prime hpr hd
  have hn := hRX.trans_lt (v.left.trans_lt (mem_Ioc.mp hi).1)
  rcases (hpr.dvd_mul.mp hf) with h|h
  · have := (Nat.prime_dvd_prime_iff_eq hpr hp).mp h
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h
    omega

/-- The unrestricted genuine prime-pair count needs only R ≤ X. -/
theorem all_pairs_le_survivors {X R : ℕ} (v : Window X) (hRX : R ≤ X) :
    ((Ioc v.lo v.hi).filter (fun n => n.Prime ∧ (2*n+1).Prime)).card ≤
      (survivors v R).card := by
  apply card_le_card
  intro n hn
  obtain ⟨hi,hp,hq⟩ := mem_filter.mp hn
  exact genuine_survives v hRX hi hp hq

theorem rows_subset {X R : ℕ} (v : Window X) (Q c : ℕ) (hRX : R ≤ X)
    (hrough : R^200 < (cap X)^19) : rows v Q c ⊆ survivors v R := by
  intro n hn
  obtain ⟨hi,hp,_,_,hfactors⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hi,Nat.coprime_of_dvd ?_⟩
  intro p hpr hd hf
  have hsmall := small_prime hpr hd
  rcases (hpr.dvd_mul.mp hf) with h|h
  · have heq := (Nat.prime_dvd_prime_iff_eq hpr hp).mp h
    have hn := hRX.trans_lt (v.left.trans_lt (mem_Ioc.mp hi).1)
    omega
  · have hnz : companion n ≠ 0 := by simp [companion]
    have hmem : p ∈ factors n := (Nat.mem_primeFactorsList_iff_dvd hnz hpr).mpr h
    exact (Nat.not_lt_of_ge ((hfactors p hmem).trans (Nat.pow_le_pow_left hsmall 200))) hrough

/-- Disjoint one-factor and two-factor classes, and inclusion of the high
semiprime class in the full semiprime class, bound all original weights. -/
theorem weight_order {X : ℕ} (v : Window X) (Q c : ℕ) :
    0 ≤ (counts v Q c).Ew ∧ (counts v Q c).Ew ≤ (counts v Q c).W ∧
      ((counts v Q c).prime : ℝ) ≤ (counts v Q c).W ∧
      (counts v Q c).W ≤ (counts v Q c).rough := by
  let T := counts v Q c
  have hs : T.semiB ≤ T.semiA := by
    change (∑ n ∈ rows v Q c, if (factors n).length = 2 ∧ marks X n = 0 then 1 else 0) ≤
      ∑ n ∈ rows v Q c, if (factors n).length = 2 then 1 else 0
    apply sum_le_sum
    intro n _
    split_ifs <;> omega
  have hd : T.prime + T.semiA ≤ T.rough := by
    change (∑ n ∈ rows v Q c, if (factors n).length = 1 then 1 else 0) +
      (∑ n ∈ rows v Q c, if (factors n).length = 2 then 1 else 0) ≤ (rows v Q c).card
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _n ∈ rows v Q c, 1 := by
        apply sum_le_sum
        intro n _
        split_ifs <;> omega
      _ = _ := by simp
  have hs' : (T.semiB : ℝ) ≤ T.semiA := by exact_mod_cast hs
  have hd' : (T.prime : ℝ) + T.semiA ≤ T.rough := by exact_mod_cast hd
  change 0 ≤ T.Ew ∧ T.Ew ≤ T.W ∧ (T.prime : ℝ) ≤ T.W ∧ T.W ≤ T.rough
  have hn : 0 ≤ T.Ew := by unfold Counts.Ew; positivity
  refine ⟨hn,?_,?_,?_⟩
  · unfold Counts.W; linarith [T.prime.cast_nonneg (α := ℝ)]
  · unfold Counts.W; linarith
  · unfold Counts.W Counts.Ew; linarith

/-- The genuine prime count and both Chen weights satisfy the same upper
bound by the cardinality of the polynomial survivors. -/
theorem all_counts_le_survivors {X R : ℕ} (v : Window X) (Q c : ℕ)
    (hRX : R ≤ X) (hrough : R^200 < (cap X)^19) :
    ((counts v Q c).prime : ℝ) ≤ (survivors v R).card ∧
    (counts v Q c).W ≤ (survivors v R).card ∧
    (counts v Q c).Ew ≤ (survivors v R).card := by
  have hh : ((counts v Q c).rough : ℝ) ≤ (survivors v R).card := by
    exact_mod_cast card_le_card (rows_subset v Q c hRX hrough)
  obtain ⟨_,he,hp,hw⟩ := weight_order v Q c
  exact ⟨hp.trans (hw.trans hh),hw.trans hh,he.trans (hw.trans hh)⟩

end SGTwoSurvives

namespace SophieGermain

open Finset

private theorem small_odd_divisors (T : ℕ) :
    SGOddHarmonic.oddSq T ⊆
      (sieveProduct 2 (T^2)).divisors.filter (fun d => d ≤ T) := by
  intro d hd
  obtain ⟨hdI,hodd,hsf⟩ := mem_filter.mp hd
  obtain ⟨h1,hdT⟩ := mem_Icc.mp hdI
  have hP := sieveProduct_squarefree 2 (T^2)
  apply mem_filter.mpr
  refine ⟨Nat.mem_divisors.mpr ⟨?_,hP.ne_zero⟩,hdT⟩
  apply (Nat.factorization_le_iff_dvd (by omega) hP.ne_zero).mp
  intro p
  by_cases hp : p ∈ d.primeFactors
  · have hp' := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hne : p ≠ 2 := by
      rintro rfl
      obtain ⟨k,hk⟩ := hodd
      omega
    have hpT := (Nat.le_of_dvd (by omega) hpd).trans hdT
    have hnd : ¬p ∣ 2 := by
      intro h
      rcases (Nat.dvd_prime Nat.prime_two).mp h with e|e
      · exact hp'.ne_one e
      · exact hne e
    have hin : p ∈ sievePrimes 2 (T^2) := by
      apply mem_filter.mpr
      refine ⟨mem_range.mpr ?_, hp', hne, hnd⟩
      have := hp'.two_le
      nlinarith
    have hprod := (prime_dvd_sieveProduct 2 (T^2) hp').mpr hin
    change d.factorization p ≤ (sieveProduct 2 (T^2)).factorization p
    rw [Nat.factorization_eq_one_of_squarefree hsf hp' hpd]
    exact hp'.factorization_pos_of_dvd hP.ne_zero hprod
  · have hzero : d.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    change d.factorization p ≤ _
    simp [hzero]

theorem interval_denominator_log_square (T : ℕ) :
    (Real.log ((T:ℝ)+1))^2 ≤
      9 * SGTwoSieve.denominator (sieveProduct 2 (T^2)) (T^2) := by
  let P := sieveProduct 2 (T^2)
  have non : ¬2 ∣ P := by
    intro h
    exact (mem_filter.mp ((prime_dvd_sieveProduct 2 (T^2) Nat.prime_two).mp h)).2.2.1 rfl
  have das := SGTwoDenom.denominator_dominates_square P T (T^2)
    (sieveProduct_squarefree 2 (T^2)) non (le_refl _)
  have comp : (∑ d ∈ SGOddHarmonic.oddSq T, (d:ℝ)⁻¹) ≤
      ∑ d ∈ P.divisors with d ≤ T, (d:ℝ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg (small_odd_divisors T) (fun d _ _ => by positivity)
  have l := SGOddHarmonic.log_le_three_odd_squarefree_harmonic T
  have l0 : 0 ≤ Real.log ((T:ℝ)+1) := Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) T; linarith)
  have hh := pow_le_pow_left₀ l0 (l.trans (mul_le_mul_of_nonneg_left comp (by norm_num))) 2
  simp only [one_div] at das
  change _ ≤ 9 * SGTwoSieve.denominator P (T^2)
  change _ ≤ SGTwoSieve.denominator P (T^2) at das
  nlinarith only [hh,das]

/-- An unconditional upper bound with an absolute constant, valid for every
window of length at least two and every progression. -/
theorem rough_window_upper {X : ℕ} (v : Window X) (Q c : ℕ) (hh : 2 ≤ v.hi-v.lo) :
    ((counts v Q c).rough : ℝ) ≤
      9232 * ((v.hi-v.lo : ℕ):ℝ) / (Real.log ((v.hi-v.lo : ℕ):ℝ))^2 := by
  let h := v.hi-v.lo
  have hx : h ≤ X := by dsimp [h]; have := v.left; have := v.right; omega
  obtain ⟨T,hT,hTX,hr,hcalc⟩ := SGDyadicCutoff.exists_integer_cutoff hh hx
  have hs := SGTwoSieve.interval_survivor_upper v.lo v.hi (T^2) v.ordered
    (by exact Nat.one_le_pow 2 T hT)
  have hcard : ((counts v Q c).rough : ℝ) ≤ (SGTwoSurvives.survivors v (T^2)).card := by
    exact_mod_cast card_le_card (SGTwoSurvives.rows_subset v Q c hTX hr)
  have hlog : 0 < Real.log ((T:ℝ)+1) := Real.log_pos (by exact_mod_cast (by omega : 1 < T+1))
  have hl := interval_denominator_log_square T
  let G := SGTwoSieve.denominator (sieveProduct 2 (T^2)) (T^2)
  change _ ≤ 9 * G at hl
  have hG : 0 < G := by nlinarith only [hl, sq_pos_of_pos hlog]
  have hmain : (h:ℝ)/G ≤ 9*(h:ℝ)/(Real.log ((T:ℝ)+1))^2 := by
    apply (div_le_div_iff₀ hG (sq_pos_of_pos hlog)).mpr
    have := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) h)
    linarith only [this]
  exact hcard.trans (hs.trans ((add_le_add_left hmain _).trans hcalc))

theorem counts_window_upper {X : ℕ} (v : Window X) (Q c : ℕ) (hh : 2 ≤ v.hi-v.lo) :
    let B : ℝ := 9232 * ((v.hi-v.lo : ℕ):ℝ) / (Real.log ((v.hi-v.lo : ℕ):ℝ))^2
    ((counts v Q c).prime : ℝ) ≤ B ∧ (counts v Q c).W ≤ B ∧ (counts v Q c).Ew ≤ B := by
  have hu := rough_window_upper v Q c hh
  obtain ⟨_,he,hp,hw⟩ := SGTwoSurvives.weight_order v Q c
  exact ⟨hp.trans (hw.trans hu), hw.trans hu, he.trans (hw.trans hu)⟩

end SophieGermain

namespace SophieGermain

open Finset

private theorem factors_product_lower {x : ℕ} (fs : List ℕ)
    (h : ∀ r ∈ fs, x^19 ≤ r^200) :
    x^(19 * fs.length) ≤ fs.prod^200 := by
  induction fs with
  | nil => simp
  | cons r fs ih =>
    simp only [List.length_cons, Nat.mul_succ, pow_add, List.prod_cons, mul_pow]
    rw [mul_comm (r^200)]
    exact Nat.mul_le_mul (ih (fun s hs => h s (List.mem_cons_of_mem _ hs)))
      (h r List.mem_cons_self)

/-- The cutoff on the actual window rows bounds their companion factor count. -/
theorem rough_companion_exponent_le_nine {X p : ℕ} (v : Window X) (Q c : ℕ)
    (hp : p ∈ rows v Q c) : SGMoment.companionExponent p ≤ 9 := by
  obtain ⟨hi, _, _, _, hrough⟩ := mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hi
  have hx : 1 < cap X := by have := v.left; have := v.right; unfold cap; omega
  have hd : companion p ≤ cap X := by have := v.right; unfold companion cap; omega
  have hprod := Nat.prod_primeFactorsList (n := companion p) (by simp [companion])
  change (factors p).prod = companion p at hprod
  have hpow := factors_product_lower (factors p) hrough
  rw [hprod] at hpow
  have he : 19 * (factors p).length ≤ 200 := by
    by_contra! hn
    exact (Nat.pow_lt_pow_right hx hn).not_ge (hpow.trans (Nat.pow_le_pow_left hd 200))
  change (factors p).length - 1 ≤ 9
  omega

noncomputable def roughMoment {X : ℕ} (v : Window X) (Q c : ℕ) (t : ℝ) : ℝ :=
  SGMoment.moment (rows v Q c) (fun _ => 1) SGMoment.companionExponent t

private theorem rough_row_minorant (k : ℕ) (hk : k ≤ 9) :
    1024*(1/4:ℝ)^k - 514*(1/2:ℝ)^k + 1 ≤ 511*(0:ℝ)^k := by
  interval_cases k <;> norm_num

/-- A quadratic expression in the two moments and the total mass which is
exact at the three contact exponents has uniquely determined coefficients. -/
theorem rough_minorant_unique_contacts (A B C : ℝ)
    (h : ∀ k ∈ ({0,1,9} : Finset ℕ),
      A*(1/4:ℝ)^k + B*(1/2:ℝ)^k + C = (0:ℝ)^k) :
    A = 1024/511 ∧ B = -(514/511) ∧ C = 1/511 := by
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₉ := h 9 (by decide)
  norm_num at h₀ h₁ h₉
  constructor
  · linarith
  constructor <;> linarith

/-- On every exponent allowed by the rough cutoff the new minorant
dominates the ordinary two-moment lower bound. -/
theorem rough_minorant_improvement (k : ℕ) (hk : k ≤ 9) :
    511*(2*(1/4:ℝ)^k - (1/2:ℝ)^k) ≤ 1024*(1/4:ℝ)^k - 514*(1/2:ℝ)^k + 1 := by
  interval_cases k <;> norm_num

/-- The quadratic minorant touches the exact prime indicator on exponents
0, 1, and 9. All remaining rows lie on its minorizing side. -/
theorem rough_moment_minorant {X : ℕ} (v : Window X) (Q c : ℕ) :
    1024 * roughMoment v Q c (1/4) - 514 * roughMoment v Q c (1/2) +
      ((counts v Q c).rough : ℝ) ≤ 511 * ((counts v Q c).prime : ℝ) := by
  have hsum := Finset.sum_le_sum (s := rows v Q c) (fun p hp =>
    rough_row_minorant _ (rough_companion_exponent_le_nine v Q c hp))
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    mul_one] at hsum
  have hzero : (∑ p ∈ rows v Q c, (0:ℝ)^SGMoment.companionExponent p) =
      ((counts v Q c).prime : ℝ) := by
    change _ = ((∑ p ∈ rows v Q c, if (factors p).length = 1 then 1 else 0 : ℕ) : ℝ)
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := (mem_filter.mp hp).2.1
    have hpos : 0 < (factors p).length :=
      ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr
        (show 1 < companion p by have := hp'.pos; unfold companion; omega)
    change (0:ℝ)^((factors p).length - 1) = _
    by_cases hk : (factors p).length = 1
    · simp [hk]
    · have hn : (factors p).length - 1 ≠ 0 := by omega
      simp [hk, zero_pow hn]
  rw [hzero] at hsum
  simpa [roughMoment, SGMoment.moment, counts] using hsum

end SophieGermain

/-! Loss of coprimality when an unsifted mass is used for semiprime companions. -/

namespace SGNonunit

open Finset

private theorem harmonic_sum (D : ℕ) :
    (∑ j ∈ Ioc 0 D, (j : ℝ)⁻¹) = (harmonic D : ℝ) := by
  have he : Ioc 0 D = Icc 1 D := by
    ext i
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [he, harmonic_eq_sum_Icc, Rat.cast_sum]
  simp

/-- The weight of all multiples of p in the divisibility majorant has the
exact harmonic mass K/p times H_{floor(D/p)}. -/
theorem multiples_mass (D p : ℕ) (hp : 0 < p) (K : ℝ) :
    (∑ d ∈ Ioc 0 D, if p ∣ d then K / (d : ℝ) else 0) =
      (K / (p : ℝ)) * (harmonic (D/p) : ℝ) := by
  classical
  have he : (Ioc 0 D).filter (fun d => p ∣ d) = (Ioc 0 (D/p)).image (fun j => j*p) := by
    ext d
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨hd,hD⟩,⟨j,rfl⟩⟩
      refine ⟨j,⟨?_,(Nat.le_div_iff_mul_le hp).mpr ?_⟩,Nat.mul_comm _ _⟩
      · by_contra! hz
        have := Nat.eq_zero_of_le_zero hz
        simp [this] at hd
      · simpa [Nat.mul_comm] using hD
    · rintro ⟨j,⟨hj,hjD⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hj hp,(Nat.le_div_iff_mul_le hp).mp hjD⟩,dvd_mul_left p j⟩
  rw [← Finset.sum_filter, he, Finset.sum_image]
  · rw [← harmonic_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [Nat.cast_mul, div_eq_mul_inv, mul_assoc, mul_comm]
  · intro i _ j _ hh
    exact Nat.eq_of_mul_eq_mul_right hp hh

/-- A single semiprime companion can lose at most two harmonic tails. The
prime factors need not be distinct. -/
theorem one_companion {D r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (Z K : ℝ) (hZ : 0 < Z) (hK : 0 ≤ K) (hrZ : Z ≤ r) (hsZ : Z ≤ s)
    (w : ℕ → ℝ) (hw : ∀ d ∈ Ioc 0 D, |w d| ≤ K / (d : ℝ)) :
    (∑ d ∈ Ioc 0 D, if (r*s).Coprime d then 0 else |w d|) ≤
      2 * K * (1 + Real.log (D : ℝ)) / Z := by
  have hcomp (d : ℕ) (hd : d ∈ Ioc 0 D) :
      (if (r*s).Coprime d then 0 else |w d|) ≤
        (if r ∣ d then K / (d:ℝ) else 0) + (if s ∣ d then K / (d:ℝ) else 0) := by
    have hnon : 0 ≤ K / (d:ℝ) := div_nonneg hK d.cast_nonneg
    have hiff : (r*s).Coprime d ↔ ¬r ∣ d ∧ ¬s ∣ d := by
      rw [Nat.coprime_mul_iff_left,hr.coprime_iff_not_dvd,hs.coprime_iff_not_dvd]
    by_cases hrd : r ∣ d <;> by_cases hsd : s ∣ d <;> simp [hiff,hrd,hsd] <;>
      linarith [hw d hd]
  have hm (p : ℕ) (hpZ : Z ≤ p) :
      K / (p : ℝ) * (harmonic (D/p) : ℝ) ≤ K / Z * (1 + Real.log D) := by
    have hhar : (harmonic (D/p) : ℝ) ≤ 1 + Real.log (D:ℝ) := by
      apply le_trans _ (harmonic_le_one_add_log D)
      rw [← harmonic_sum, ← harmonic_sum]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨hj,hjn⟩ := mem_Ioc.mp hj
        exact mem_Ioc.mpr ⟨hj,hjn.trans (Nat.div_le_self _ _)⟩
      · intros
        positivity
    exact mul_le_mul (div_le_div_of_nonneg_left hK hZ hpZ) hhar
      (by rw [← harmonic_sum]; exact Finset.sum_nonneg (fun _ _ => by positivity))
      (div_nonneg hK hZ.le)
  calc
    _ ≤ _ := Finset.sum_le_sum hcomp
    _ = _ := Finset.sum_add_distrib
    _ = _ := by rw [multiples_mass D r hr.pos K, multiples_mass D s hs.pos K]
    _ ≤ _ := add_le_add (hm r hrZ) (hm s hsZ)
    _ = _ := by ring

/-- Summing the loss over arbitrary raw rows, even if two rows have the same
companion, gives a bound uniform in the moduli. -/
theorem semiprime_nonunit_loss {ι : Type*} (rows : Finset ι) (q r s : ι → ℕ)
    (D : ℕ) (Z K : ℝ) (hZ : 0 < Z) (hK : 0 ≤ K)
    (hrows : ∀ i ∈ rows, q i = r i * s i ∧ (r i).Prime ∧ (s i).Prime ∧
        Z ≤ (r i : ℝ) ∧ Z ≤ (s i : ℝ))
    (w : ℕ → ℝ) (hw : ∀ d ∈ Ioc 0 D, |w d| ≤ K / (d : ℝ)) :
    (∑ d ∈ Ioc 0 D, |w d| * (∑ i ∈ rows, if (q i).Coprime d then (0:ℝ) else 1)) ≤
      2 * (rows.card : ℝ) * K * (1 + Real.log (D : ℝ)) / Z := by
  have he : (∑ d ∈ Ioc 0 D,
        |w d| * (∑ i ∈ rows, if (q i).Coprime d then (0:ℝ) else 1)) =
      ∑ i ∈ rows, ∑ d ∈ Ioc 0 D, if (q i).Coprime d then 0 else |w d| := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  rw [he]
  calc
    _ ≤ ∑ _i ∈ rows, 2 * K * (1 + Real.log (D : ℝ)) / Z := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hq,hr,hs,hzr,hzs⟩ := hrows i hi
      rw [hq]
      exact one_companion hr hs Z K hZ hK hzr hzs w hw
    _ = _ := by simp; ring

end SGNonunit

namespace SophieGermain

open Finset

theorem roughMoment_zero {X : ℕ} (v : Window X) (Q c : ℕ) :
    roughMoment v Q c 0 = ((counts v Q c).prime : ℝ) := by
  change (∑ p ∈ rows v Q c, 1 * (0:ℝ)^SGMoment.companionExponent p) =
    ((∑ p ∈ rows v Q c, if (factors p).length = 1 then 1 else 0 : ℕ) : ℝ)
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := (mem_filter.mp hp).2.1
  have hpos : 0 < (factors p).length :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr
      (show 1 < companion p by have := hp'.pos; unfold companion; omega)
  change 1 * (0:ℝ)^((factors p).length - 1) = _
  by_cases hk : (factors p).length = 1
  · simp [hk]
  · have hn : (factors p).length - 1 ≠ 0 := by omega
    simp [hk, zero_pow hn]

theorem roughMoment_one {X : ℕ} (v : Window X) (Q c : ℕ) :
    roughMoment v Q c 1 = ((counts v Q c).rough : ℝ) := by
  simp [roughMoment, SGMoment.moment, counts]

/-- Uniform approximation to genuine-pair mass relative to any positive
scale on which the number of rough rows has a uniform upper bound. -/
theorem normalized_two_moment_error {X : ℕ} (v : Window X) (Q c : ℕ)
    {B C t : ℝ} (hB : 0 < B) (hr : ((counts v Q c).rough : ℝ) ≤ C*B)
    (ht : 0 ≤ t) (h2t : 2*t ≤ 1) :
    let D := ((counts v Q c).prime : ℝ) - (2*roughMoment v Q c t - roughMoment v Q c (2*t))
    0 ≤ D/B ∧ D/B ≤ 4*C*t^2 := by
  dsimp only
  have hl := SGMoment.two_moment_lower (rows v Q c) (fun _ => (1:ℝ))
    SGMoment.companionExponent (by simp) ht
  change 2*roughMoment v Q c t - roughMoment v Q c (2*t) ≤ roughMoment v Q c 0 at hl
  rw [roughMoment_zero] at hl
  have hu := SGMoment.two_moment_error (rows v Q c) (fun _ => (1:ℝ))
    SGMoment.companionExponent (by simp) ht h2t
  change (1:ℝ)^2 * (roughMoment v Q c 0 - (2*roughMoment v Q c t -
    roughMoment v Q c (2*t))) ≤ (2*t)^2 * roughMoment v Q c 1 at hu
  rw [one_pow, one_mul, roughMoment_zero, roughMoment_one] at hu
  refine ⟨div_nonneg (sub_nonneg.mpr hl) hB.le, (div_le_iff₀ hB).mpr ?_⟩
  exact hu.trans ((mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans_eq (by ring))

end SophieGermain

/-! Uniform-in-scale quadratic approximation and one-sided moment limits. -/

namespace SGMomentLimit

open Filter
open scoped Topology

/-- At a fixed parameter, an eventual error in [0,e] puts both limiting
extrema of the approximant within e of those of the bounded target. -/
theorem limiting_bands {ι : Type*} {F : Filter ι} [F.NeBot] {n s : ι → ℝ}
    {B e : ℝ} (bounded : ∀ᶠ i in F, 0 ≤ n i ∧ n i ≤ B)
    (approx : ∀ᶠ i in F, 0 ≤ n i-s i ∧ n i-s i ≤ e) :
    (limsup n F-e ≤ limsup s F ∧ limsup s F ≤ limsup n F) ∧
    (liminf n F-e ≤ liminf s F ∧ liminf s F ≤ liminf n F) := by
  have nl : F.IsBoundedUnder (· ≥ ·) n :=
    isBoundedUnder_of_eventually_ge (bounded.mono (fun _ hi => hi.1))
  have nu : F.IsBoundedUnder (· ≤ ·) n :=
    isBoundedUnder_of_eventually_le (bounded.mono (fun _ hi => hi.2))
  have sl : F.IsBoundedUnder (· ≥ ·) s := by
    apply isBoundedUnder_of_eventually_ge (a := -e)
    filter_upwards [bounded,approx] with i hn ha
    linarith [hn.1,ha.2]
  have su : F.IsBoundedUnder (· ≤ ·) s := by
    apply isBoundedUnder_of_eventually_le (a := B)
    filter_upwards [bounded,approx] with i hn ha
    linarith [hn.2,ha.1]
  have bl : F.IsBoundedUnder (· ≥ ·) (fun i => n i-e) := by
    apply isBoundedUnder_of_eventually_ge (a := -e)
    filter_upwards [bounded] with i hi
    linarith [hi.1]
  have down : ∀ᶠ i in F, n i-e ≤ s i := approx.mono (fun _ hi => by linarith [hi.2])
  have up : ∀ᶠ i in F, s i ≤ n i := approx.mono (fun _ hi => by linarith [hi.1])
  constructor
  · rw [← limsup_sub_const F n e nu nl.isCobounded_le]
    exact ⟨limsup_le_limsup down bl.isCobounded_le su,
      limsup_le_limsup up sl.isCobounded_le nu⟩
  · rw [← liminf_sub_const F n e nu.isCobounded_ge nl]
    exact ⟨liminf_le_liminf down bl su.isCobounded_ge,
      liminf_le_liminf up sl nu.isCobounded_ge⟩

private theorem quadratic_squeeze {g : ℝ → ℝ} (L C : ℝ)
    (h : ∀ t ∈ Set.Ioo (0:ℝ) (1/2), L-C*t^2 ≤ g t ∧ g t ≤ L) :
    Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have lo : Tendsto (fun t : ℝ => L-C*t^2) (𝓝[>] 0) (𝓝 L) := by
    have hl : Tendsto (fun t : ℝ => L-C*t^2) (𝓝[>] 0) (𝓝 (L-C*(0:ℝ)^2)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds |>.pow 2))
    simpa using hl
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), L-C*t^2 ≤ g t ∧ g t ≤ L := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with t ht using h t ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    (hv.mono (fun _ ht => ht.1)) (hv.mono (fun _ ht => ht.2))

/-- The same constant C works for every sufficiently small t; the
eventual-in-i threshold may depend on t. No convergence of n is required. -/
theorem quadratic_moment_limits {ι : Type*} (F : Filter ι) [F.NeBot]
    (n : ι → ℝ) (S : ℝ → ι → ℝ) (B C : ℝ)
    (bounded : ∀ᶠ i in F, 0 ≤ n i ∧ n i ≤ B)
    (approx : ∀ t ∈ Set.Ioo (0:ℝ) (1/2),
      ∀ᶠ i in F, 0 ≤ n i-S t i ∧ n i-S t i ≤ C*t^2) :
    Tendsto (fun t => limsup (S t) F) (𝓝[>] 0) (𝓝 (limsup n F)) ∧
    Tendsto (fun t => liminf (S t) F) (𝓝[>] 0) (𝓝 (liminf n F)) := by
  constructor
  · exact quadratic_squeeze _ C fun t ht => (limiting_bands bounded (approx t ht)).1
  · exact quadratic_squeeze _ C fun t ht => (limiting_bands bounded (approx t ht)).2

end SGMomentLimit

namespace SGMomentPos

open Filter
open scoped Topology

/-- A positive upper limiting target gives a positive upper limiting approximant
for every sufficiently small positive parameter. -/
theorem eventually_positive {ι : Type*} (F : Filter ι) [F.NeBot]
    (n : ι → ℝ) (S : ℝ → ι → ℝ) (B C : ℝ)
    (bounded : ∀ᶠ i in F, 0 ≤ n i ∧ n i ≤ B)
    (approx : ∀ t ∈ Set.Ioo (0:ℝ) (1/2),
      ∀ᶠ i in F, 0 ≤ n i-S t i ∧ n i-S t i ≤ C*t^2)
    (positive : 0 < limsup n F) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < limsup (S t) F :=
  (SGMomentLimit.quadratic_moment_limits F n S B C bounded approx).1.eventually_const_lt positive

/-- For any prescribed positive upper cutoff delta, one positive limiting
signed moment is necessary and sufficient for positive limiting target mass. -/
theorem positive_iff_small_witness {ι : Type*} (F : Filter ι) [F.NeBot]
    (n : ι → ℝ) (S : ℝ → ι → ℝ) (B C : ℝ)
    (bounded : ∀ᶠ i in F, 0 ≤ n i ∧ n i ≤ B)
    (approx : ∀ t ∈ Set.Ioo (0:ℝ) (1/2),
      ∀ᶠ i in F, 0 ≤ n i-S t i ∧ n i-S t i ≤ C*t^2)
    {δ : ℝ} (hδ : 0 < δ) :
    0 < limsup n F ↔ ∃ t ∈ Set.Ioo (0:ℝ) (1/2), t < δ ∧ 0 < limsup (S t) F := by
  constructor
  · intro pos
    have h : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo (0:ℝ) (1/2) ∧
        t < δ ∧ 0 < limsup (S t) F := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2),
        Ioo_mem_nhdsGT hδ, eventually_positive F n S B C bounded approx pos] with t ht htd hp
      exact ⟨ht,htd.2,hp⟩
    obtain ⟨t,ht,htd,hp⟩ := h.exists
    exact ⟨t,ht,htd,hp⟩
  · rintro ⟨t,ht,_,hp⟩
    exact hp.trans_le (SGMomentLimit.limiting_bands bounded (approx t ht)).1.2

theorem positive_iff_witness {ι : Type*} (F : Filter ι) [F.NeBot]
    (n : ι → ℝ) (S : ℝ → ι → ℝ) (B C : ℝ)
    (bounded : ∀ᶠ i in F, 0 ≤ n i ∧ n i ≤ B)
    (approx : ∀ t ∈ Set.Ioo (0:ℝ) (1/2),
      ∀ᶠ i in F, 0 ≤ n i-S t i ∧ n i-S t i ≤ C*t^2) :
    0 < limsup n F ↔ ∃ t ∈ Set.Ioo (0:ℝ) (1/2), 0 < limsup (S t) F := by
  constructor
  · intro hp
    obtain ⟨t,ht,_,hpos⟩ := (positive_iff_small_witness F n S B C bounded approx
      (by norm_num : (0:ℝ) < 1)).mp hp
    exact ⟨t,ht,hpos⟩
  · rintro ⟨t,ht,hp⟩
    exact hp.trans_le (SGMomentLimit.limiting_bands bounded (approx t ht)).1.2

end SGMomentPos

namespace SophieGermain

open Filter Topology

noncomputable def densityScale (h : ℕ) : ℝ := (h:ℝ) / (Real.log (h:ℝ))^2

theorem densityScale_pos {h : ℕ} (hh : 2 ≤ h) : 0 < densityScale h := by
  have h1 : (1:ℝ) < h := by exact_mod_cast (by omega : 1 < h)
  unfold densityScale
  exact div_pos (by linarith) (sq_pos_of_pos (Real.log_pos h1))

/-- Uniform error for the signed two-moment test at the prime-pair scale. -/
theorem uniform_window_moment {X : ℕ} (v : Window X) (Q c : ℕ) (hh : 2 ≤ v.hi-v.lo)
    {t : ℝ} (ht : 0 ≤ t) (h2t : 2*t ≤ 1) :
    let D := ((counts v Q c).prime : ℝ) - (2*roughMoment v Q c t - roughMoment v Q c (2*t))
    0 ≤ D / densityScale (v.hi-v.lo) ∧ D / densityScale (v.hi-v.lo) ≤ 36928*t^2 := by
  have h := rough_window_upper v Q c hh
  rw [mul_div_assoc] at h
  simpa only [show (4:ℝ)*9232 = 36928 by norm_num] using
    normalized_two_moment_error v Q c (densityScale_pos hh) h ht h2t

noncomputable def dyadicPairMass (Q c X : ℕ) : ℝ :=
  ((counts (dyad X) Q c).prime:ℝ) / densityScale X
noncomputable def dyadicSignedMoment (Q c : ℕ) (t : ℝ) (X : ℕ) : ℝ :=
  (2*roughMoment (dyad X) Q c t - roughMoment (dyad X) Q c (2*t)) / densityScale X

private theorem dyadic_estimates (Q c : ℕ) :
    (∀ᶠ X in atTop, 0 ≤ dyadicPairMass Q c X ∧ dyadicPairMass Q c X ≤ 9232) ∧
    (∀ t ∈ Set.Ioo (0:ℝ) (1/2), ∀ᶠ X in atTop,
      0 ≤ dyadicPairMass Q c X - dyadicSignedMoment Q c t X ∧
      dyadicPairMass Q c X - dyadicSignedMoment Q c t X ≤ 36928*t^2) := by
  constructor
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with X hX
    have len : (dyad X).hi - (dyad X).lo = X := by simp [dyad]; omega
    have bound := (counts_window_upper (dyad X) Q c (by simpa only [len] using hX)).1
    rw [len, mul_div_assoc] at bound
    apply And.intro (div_nonneg (Nat.cast_nonneg _) (densityScale_pos hX).le)
    exact (div_le_iff₀ (densityScale_pos hX)).mpr bound
  · intro t ht
    filter_upwards [eventually_ge_atTop (2:ℕ)] with X hX
    have len : (dyad X).hi - (dyad X).lo = X := by simp [dyad]; omega
    have err := uniform_window_moment (dyad X) Q c (by simpa only [len] using hX) ht.1.le (by linarith [ht.2])
    dsimp only at err
    rw [len] at err
    simpa only [dyadicPairMass, dyadicSignedMoment, ← sub_div] using err

/-- At the density scale, taking t down to zero commutes with the
upper and lower limits over actual dyadic windows in any fixed class. -/
theorem dyadic_pair_moment_limits (Q c : ℕ) :
    Tendsto (fun t => limsup (dyadicSignedMoment Q c t) atTop) (𝓝[>] 0)
      (𝓝 (limsup (dyadicPairMass Q c) atTop)) ∧
    Tendsto (fun t => liminf (dyadicSignedMoment Q c t) atTop) (𝓝[>] 0)
      (𝓝 (liminf (dyadicPairMass Q c) atTop)) :=
  SGMomentLimit.quadratic_moment_limits atTop _ _ 9232 36928
    (dyadic_estimates Q c).1 (dyadic_estimates Q c).2

/-- One fixed positive moment witness is equivalent to a density-order
lower along a sequence of dyads. It remains to produce such a witness. -/
theorem dyadic_positive_witness (Q c : ℕ) :
    0 < limsup (dyadicPairMass Q c) atTop ↔
      ∃ t ∈ Set.Ioo (0:ℝ) (1/2), 0 < limsup (dyadicSignedMoment Q c t) atTop :=
  SGMomentPos.positive_iff_witness atTop _ _ 9232 36928
    (dyadic_estimates Q c).1 (dyadic_estimates Q c).2

end SophieGermain

namespace SophieGermain

open Filter

/-- For prime pairs above 3 the requested mod-4 class is precisely the
admissible class 11 modulo 12. -/
theorem restricted_class {p : ℕ} (hp3 : 3 < p) (hp : p.Prime) (hq : (companion p).Prime) :
    p % 4 = 3 ↔ p % 12 = 11 := by
  have h1 : ¬3 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
  have hq3 : 3 < companion p := by dsimp [companion]; omega
  have h2 : ¬3 ∣ companion p := by
    intro hd
    rcases (Nat.dvd_prime hq).mp hd with h|h <;> omega
  unfold companion at h2
  have h0 : p % 3 ≠ 0 := fun h => h1 (Nat.dvd_of_mod_eq_zero h)
  have hn1 : p % 3 ≠ 1 := by
    intro h
    apply h2
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod, h]
  have hm3 : p % 3 = 2 := by omega
  have hr3 : (p%12)%3 = 2 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12)]
  rw [← Nat.mod_mod_of_dvd p (by decide : 4 ∣ 12)]
  have hr := Nat.mod_lt p (by decide : 0 < 12)
  generalize heq : p % 12 = r at hr hr3 ⊢
  interval_cases r <;> norm_num at *

/-- A positive upper limit at the density scale forces arbitrarily large
actual prime pairs rather than only rough rows. -/
theorem density_forces_pairs (Q c : ℕ) (pos : 0 < limsup (dyadicPairMass Q c) atTop) :
    ∀ K : ℕ, ∃ p > K, p.Prime ∧ p % Q = c ∧ (companion p).Prime := by
  intro K
  by_contra! none
  have z : dyadicPairMass Q c =ᶠ[atTop] (fun _ => (0:ℝ)) := by
    filter_upwards [eventually_ge_atTop K] with X hX
    have hcount : (counts (dyad X) Q c).prime = 0 := by
      by_contra hne
      have hpos := Nat.pos_of_ne_zero hne
      have surplus : (counts (dyad X) Q c).Ew < (counts (dyad X) Q c).W := by
        simpa only [Counts.W,lt_add_iff_pos_left,Nat.cast_pos] using hpos
      obtain ⟨p,hp,prime,hc,hq⟩ := (surplus_iff (dyad X) Q c).mp surplus
      exact none p (lt_of_le_of_lt hX (Finset.mem_Ioc.mp hp).1) prime hc hq
    simp [dyadicPairMass,hcount]
  have hz := limsup_congr z
  rw [limsup_const] at hz
  linarith

theorem fixed_moment_forces_restricted_pairs
    (witness : ∃ t ∈ Set.Ioo (0:ℝ) (1/2),
      0 < limsup (dyadicSignedMoment 12 11 t) atTop) :
    ∀ K : ℕ, ∃ p > K, p.Prime ∧ p % 4 = 3 ∧ (companion p).Prime := by
  intro K
  obtain ⟨p,hp,hpr,hc,hq⟩ := density_forces_pairs 12 11
    ((dyadic_positive_witness 12 11).mpr witness) (max K 3)
  exact ⟨p,lt_of_le_of_lt (le_max_left _ _) hp,hpr,
    (restricted_class (lt_of_le_of_lt (le_max_right _ _) hp) hpr hq).mpr hc,hq⟩

end SophieGermain

namespace SophieGermain

open Finset

private theorem exponent_cutoff {a b x r : ℕ} (hb : 0 < b) (hh : x^a ≤ r^b) :
    (x:ℝ)^((a:ℝ)/b) ≤ r := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (by positivity) _) (by positivity) hb').mp
  rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hb'.ne',
    Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast hh

/-- Each raw switching row comes from exactly two prime factors. Their
real lower cutoff follows from the integer power test used by the pool. -/
theorem switchPool_two_rough_primes {X p : ℕ} (v : Window X) (Q c : ℕ) (high : Bool)
    (hp : p ∈ switchPool v Q c high) :
    ∃ r s : ℕ, companion p = r*s ∧ r.Prime ∧ s.Prime ∧
      (cap X:ℝ)^(19/200:ℝ) ≤ r ∧ (cap X:ℝ)^(19/200:ℝ) ≤ s := by
  obtain ⟨_, _, _, rough, hlen, _⟩ := mem_filter.mp hp
  obtain ⟨r,s,hrs⟩ := List.length_eq_two.mp hlen
  have hr : r ∈ factors p := by simp [hrs]
  have hs : s ∈ factors p := by simp [hrs]
  have hprod := Nat.prod_primeFactorsList (n := companion p) (by simp [companion])
  change (factors p).prod = companion p at hprod
  refine ⟨r,s, ?_, Nat.prime_of_mem_primeFactorsList hr, Nat.prime_of_mem_primeFactorsList hs,
    ?_, ?_⟩
  · simpa [hrs] using hprod.symm
  · exact exponent_cutoff (by decide : 0 < 200) (rough _ hr)
  · exact exponent_cutoff (by decide : 0 < 200) (rough _ hs)

/-- Aggregate loss of dropping the unit condition from the actual raw
semiprime pool, with `D` the cutoff for summing over moduli. -/
theorem switchPool_nonunit_loss {X : ℕ} (v : Window X) (Q c : ℕ) (high : Bool)
    (D : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (w : ℕ → ℝ) (hw : ∀ d ∈ Ioc 0 D, |w d| ≤ K / (d : ℝ)) :
    (∑ d ∈ Ioc 0 D, |w d| *
      (∑ p ∈ switchPool v Q c high, if (companion p).Coprime d then (0:ℝ) else 1)) ≤
      2*((switchPool v Q c high).card:ℝ)*K*(1 + Real.log (D:ℝ)) / (cap X:ℝ)^(19/200:ℝ) := by
  classical
  choose! R S hrows using fun p (hp : p ∈ switchPool v Q c high) =>
    switchPool_two_rough_primes v Q c high hp
  have hx : 0 < cap X := by unfold cap; omega
  exact SGNonunit.semiprime_nonunit_loss _ _ R S _ _ _
    (Real.rpow_pos_of_pos (by exact_mod_cast hx) _) hK hrows w hw

end SophieGermain

/-! A uniform divisor-weight envelope for squarefree switching moduli. -/

namespace SGSwitchWeightEnvelope

open Finset

private def threshold : ℕ := 8^16

/-- A universal constant obtained by charging each small prime at most once. -/
noncomputable def envelopeConstant : ℝ := 8^threshold

theorem envelopeConstant_pos : 0 < envelopeConstant := by
  unfold envelopeConstant
  positivity

theorem squarefree_tau (d : ℕ) (sf : Squarefree d) :
    d.divisors.card = 2^d.primeFactors.card := by
  rw [Nat.card_divisors sf.ne_zero, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree sf
    (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]

private theorem squarefree_phi (d : ℕ) (sf : Squarefree d) :
    d ≤ 2^d.primeFactors.card * d.totient := by
  have hd := Nat.prod_primeFactors_of_squarefree sf
  have he : d.totient = ∏ p ∈ d.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,hd,Nat.div_self (Nat.pos_of_ne_zero sf.ne_zero),one_mul]
  rw [he, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply hd.ge.trans
  apply Finset.prod_le_prod'
  intro p hp
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  omega

private theorem split_prime_factors (d : ℕ) (sf : Squarefree d) :
    threshold^d.primeFactors.card ≤ threshold^threshold * d := by
  let small := d.primeFactors.filter (· < threshold)
  have hc : small.card ≤ threshold := by
    apply le_trans (Finset.card_le_card (show small ⊆ Finset.range threshold by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2))
    simp
  have hid : (∏ p ∈ d.primeFactors, if p < threshold then threshold else 1) =
      threshold ^ small.card := by rw [← Finset.prod_filter]; simp [small]
  calc
    _ = ∏ _p ∈ d.primeFactors, threshold := by simp
    _ ≤ ∏ p ∈ d.primeFactors, (if p < threshold then threshold else 1) * p := by
      apply Finset.prod_le_prod'
      intro p hp
      split_ifs with h
      · exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_primeFactors hp)
      · simpa using le_of_not_gt h
    _ = threshold ^ small.card * d := by
      rw [Finset.prod_mul_distrib,hid,Nat.prod_primeFactors_of_squarefree sf]
    _ ≤ _ := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0 < threshold) hc)

private theorem take_root (b T k D : ℕ) (hb : b = 8^16) (hn : b^k ≤ b^T * D) :
    (8:ℝ)^k ≤ (8:ℝ)^T * (D:ℝ)^(1/16:ℝ) := by
  have hnat : (8 ^ k)^16 ≤ (8 ^ T)^16 * D := by
    simpa only [hb, ← pow_mul, Nat.mul_comm] using hn
  have hpow : ((8:ℝ)^k)^16 ≤ ((8:ℝ)^T)^16 * (D:ℝ) := by
    exact_mod_cast hnat
  have ht := Real.rpow_le_rpow (by positivity) hpow (by norm_num : 0 ≤ ((16:ℕ):ℝ)⁻¹)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.pow_rpow_inv_natCast (n := 16)
    (by positivity) (by decide), Real.pow_rpow_inv_natCast (n := 16)
    (show (0:ℝ) ≤ 8^T by positivity) (by decide)] at ht
  rw [show ((16:ℕ):ℝ) = 16 by norm_num] at ht
  simpa only [one_div] using ht

theorem omega_upper (d D : ℕ) (sf : Squarefree d) (hle : d ≤ D) :
    (8:ℝ)^d.primeFactors.card ≤ envelopeConstant * (D:ℝ)^(1/16:ℝ) :=
  take_root threshold threshold d.primeFactors.card D rfl
    ((split_prime_factors d sf).trans (Nat.mul_le_mul_left _ hle))

attribute [local irreducible] envelopeConstant

/-- The divisor-square weight used in the switching sum, for every squarefree
modulus up to D. -/
theorem weight_upper (d D : ℕ) (sf : Squarefree d) (hle : d ≤ D) :
    (d.divisors.card:ℝ)^2 / d.totient ≤ envelopeConstant * (D:ℝ)^(1/16:ℝ) / d := by
  have hp : 0 < (d.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero sf.ne_zero)
  have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero sf.ne_zero
  have hr : (d:ℝ) ≤ (2:ℝ)^d.primeFactors.card * d.totient := by
    exact_mod_cast squarefree_phi d sf
  rw [div_le_div_iff₀ hp hd, squarefree_tau d sf, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ ((2:ℝ)^d.primeFactors.card)^2 * (2^d.primeFactors.card * d.totient) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (8:ℝ)^d.primeFactors.card * d.totient := by
      rw [show (8:ℝ) = (2:ℝ)^3 by norm_num,
        pow_right_comm (2:ℝ) 3 d.primeFactors.card, pow_succ _ 2, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (omega_upper d D sf hle) hp.le

/-- The actual weight on squarefree moduli, extended by zero to all moduli. -/
noncomputable def weight (d : ℕ) : ℝ :=
  if Squarefree d then (d.divisors.card:ℝ)^2 / d.totient else 0

/-- Total nonunit loss, for the actual squarefree divisor weights and any set
of semiprime rows with both factors at least Z. -/
theorem nonunit_loss {ι : Type*} (rows : Finset ι) (q r s : ι → ℕ)
    (D : ℕ) (Z : ℝ) (hZ : 0 < Z)
    (hrows : ∀ i ∈ rows, q i = r i * s i ∧ (r i).Prime ∧ (s i).Prime ∧
        Z ≤ (r i : ℝ) ∧ Z ≤ (s i : ℝ)) :
    (∑ d ∈ Ioc 0 D, |weight d| * (∑ i ∈ rows, if (q i).Coprime d then (0:ℝ) else 1)) ≤
      2 * (rows.card:ℝ) * (envelopeConstant * (D:ℝ)^(1/16:ℝ)) * (1+Real.log D) / Z := by
  apply SGNonunit.semiprime_nonunit_loss rows q r s D Z _ hZ
    (mul_nonneg envelopeConstant_pos.le (Real.rpow_nonneg (by positivity) _)) hrows
  intro d hd
  by_cases sf : Squarefree d
  · rw [weight,if_pos sf,abs_of_nonneg (by positivity)]
    exact weight_upper d D sf (Finset.mem_Ioc.mp hd).2
  · rw [weight,if_neg sf,abs_zero]
    exact div_nonneg (mul_nonneg envelopeConstant_pos.le (Real.rpow_nonneg (by positivity) _))
      (by positivity)

/-- When both factors are at least x^(19/200) and D ≤ x, the total loss
per input row is bounded by a fixed negative power of x. -/
theorem nonunit_loss_at_scale {ι : Type*} (rows : Finset ι) (q r s : ι → ℕ)
    (D : ℕ) (x : ℝ) (hD : 1 ≤ D) (hle : (D:ℝ) ≤ x)
    (hrows : ∀ i ∈ rows, q i = r i * s i ∧ (r i).Prime ∧ (s i).Prime ∧
        x^(19/200:ℝ) ≤ (r i : ℝ) ∧ x^(19/200:ℝ) ≤ (s i : ℝ)) :
    (∑ d ∈ Ioc 0 D, |weight d| * (∑ i ∈ rows, if (q i).Coprime d then (0:ℝ) else 1)) ≤
      126 * (rows.card:ℝ) * envelopeConstant * x^(-(13/800):ℝ) := by
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hx := hD'.trans hle
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have he : (D:ℝ)^(1/16:ℝ) ≤ x^(1/16:ℝ) :=
    Real.rpow_le_rpow (by positivity) hle (by norm_num)
  have h1 : 1 ≤ x^(13/800:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hlog : 1 + Real.log D ≤ 63 * x^(13/800:ℝ) := by
    have hl := Real.log_le_rpow_div hx0.le (by norm_num : 0 < (13/800:ℝ))
    have hm := Real.log_le_log (zero_lt_one.trans_le hD') hle
    linarith
  have hlog0 : 0 ≤ 1+Real.log D := by linarith [Real.log_nonneg hD']
  have hK := envelopeConstant_pos.le
  apply (nonunit_loss rows q r s D _ (Real.rpow_pos_of_pos hx0 _) hrows).trans
  calc
    _ ≤ 2 * (rows.card:ℝ) * (envelopeConstant * x^(1/16:ℝ)) *
        (63 * x^(13/800:ℝ)) / x^(19/200:ℝ) := by gcongr
    _ = 126 * (rows.card:ℝ) * envelopeConstant *
        (x^(1/16:ℝ) * x^(13/800:ℝ) / x^(19/200:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_sub hx0,
      show (1/16:ℝ)+13/800-19/200 = -(13/800) by norm_num]

end SGSwitchWeightEnvelope

namespace SophieGermain

open Filter Finset Asymptotics SGSwitchWeightEnvelope
open scoped Topology

attribute [local irreducible] envelopeConstant

noncomputable def weightedNonunitLoss {X : ℕ} (v : Window X) (Q c : ℕ) (high : Bool)
    (D : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 D, |weight d| *
    ∑ p ∈ switchPool v Q c high, if (companion p).Coprime d then (0:ℝ) else 1

/-- The nonunit error of the actual switching rows gains a fixed power,
uniformly over the two cutoffs and all moduli up to the cap. -/
theorem weightedNonunitLoss_upper {X : ℕ} (v : Window X) (Q c : ℕ) (high : Bool)
    (D : ℕ) (hle : D ≤ cap X) :
    weightedNonunitLoss v Q c high D ≤
      126 * ((v.hi-v.lo:ℕ):ℝ) * envelopeConstant * (cap X:ℝ)^(-(13/800):ℝ) := by
  classical
  have hf : 0 ≤ envelopeConstant := envelopeConstant_pos.le
  have hx : 0 ≤ (cap X:ℝ)^(-(13/800):ℝ) := Real.rpow_nonneg (by positivity) _
  by_cases hD : D = 0
  · simp [weightedNonunitLoss, hD]
    positivity
  choose! R S hrows using fun p (hp : p ∈ switchPool v Q c high) =>
    switchPool_two_rough_primes v Q c high hp
  have h := nonunit_loss_at_scale (switchPool v Q c high) companion R S D (cap X)
    (by omega) (by exact_mod_cast hle) hrows
  have hc : (switchPool v Q c high).card ≤ v.hi-v.lo := by
    simpa only [Nat.card_Ioc] using
      (Finset.card_le_card (show switchPool v Q c high ⊆ Ioc v.lo v.hi from filter_subset _ _))
  exact h.trans (by gcongr)

/-- The actual weighted loss is little-o of window length divided by the
squared logarithm of the cap, even when the windows or residue classes vary. -/
theorem weightedNonunitLoss_isLittleO (v : (X : ℕ) → Window X) (Q c D : ℕ → ℕ)
    (high : ℕ → Bool) (hD : ∀ᶠ X in atTop, D X ≤ cap X) :
    (fun X => weightedNonunitLoss (v X) (Q X) (c X) (high X) (D X)) =o[atTop]
      (fun X => (((v X).hi-(v X).lo:ℕ):ℝ)/(Real.log (cap X:ℝ))^2) := by
  have capTop : Tendsto (fun X : ℕ => (cap X:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun X => by exact_mod_cast (show X ≤ cap X by unfold cap; omega))
      tendsto_natCast_atTop_atTop
  have hconst : 0 < (126:ℝ) * envelopeConstant := mul_pos (by norm_num) envelopeConstant_pos
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have hlog := ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : 0 < (13/800:ℝ))).comp_tendsto
    capTop).bound (div_pos hε hconst)
  filter_upwards [hD, hlog, eventually_ge_atTop 1] with X hDX hη hX
  have hx : 1 < (cap X:ℝ) := by exact_mod_cast (show 1 < cap X by unfold cap; omega)
  have hxp := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hpow := Real.rpow_pos_of_pos hxp (13/800:ℝ)
  change ‖(Real.log (cap X:ℝ))^(2:ℝ)‖ ≤ ε/(126*envelopeConstant) * ‖(cap X:ℝ)^(13/800:ℝ)‖ at hη
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hpow.le] at hη
  have bound : 126*envelopeConstant / (cap X:ℝ)^(13/800:ℝ) ≤ ε/(Real.log (cap X:ℝ))^2 := by
    apply (div_le_div_iff₀ hpow (sq_pos_of_pos hl)).mpr
    calc
      _ ≤ 126*envelopeConstant * (ε/(126*envelopeConstant) * (cap X:ℝ)^(13/800:ℝ)) :=
        mul_le_mul_of_nonneg_left hη hconst.le
      _ = _ := by field_simp [envelopeConstant_pos.ne']
  have hnon : 0 ≤ weightedNonunitLoss (v X) (Q X) (c X) (high X) (D X) := by
    unfold weightedNonunitLoss
    apply sum_nonneg
    intro d _
    apply mul_nonneg (abs_nonneg _)
    apply sum_nonneg
    intro p _
    split_ifs <;> norm_num
  rw [Real.norm_of_nonneg hnon, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
  apply (weightedNonunitLoss_upper (v X) (Q X) (c X) (high X) (D X) hDX).trans
  rw [Real.rpow_neg hxp.le]
  calc
    _ = (((v X).hi-(v X).lo:ℕ):ℝ) * (126*envelopeConstant/(cap X:ℝ)^(13/800:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg ((v X).hi-(v X).lo))
    _ = _ := by ring

end SophieGermain

namespace SophieGermain

open Finset

/-- The weighted mean discrepancy using the average over products coprime
to the progression modulus at each divisor d. -/
noncomputable def unitSwitchRemainder (pool : Finset ℕ) (Q R : ℕ) : ℝ :=
  ∑ d ∈ (sieveProduct Q R).divisors with d ≤ R^2, (d.divisors.card : ℝ)^2 *
    |(∑ p ∈ pool, if d ∣ p then (1:ℝ) else 0) -
      (∑ p ∈ pool, if (companion p).Coprime d then (1:ℝ) else 0) / d.totient|

/-- The full mass and the reduced-class mass give remainders differing by
at most the weighted number of products with a common factor. -/
theorem switchRemainder_unit_difference (pool : Finset ℕ) (Q R : ℕ) :
    |switchRemainder pool Q R pool.card - unitSwitchRemainder pool Q R| ≤
      ∑ d ∈ Ioc 0 (R^2), |SGSwitchWeightEnvelope.weight d| *
        (∑ p ∈ pool, if (companion p).Coprime d then (0:ℝ) else 1) := by
  let P := sieveProduct Q R
  let mods := P.divisors.filter (fun d => d ≤ R^2)
  let actual := fun d : ℕ => ∑ p ∈ pool, if d ∣ p then (1:ℝ) else 0
  let units := fun d : ℕ => ∑ p ∈ pool, if (companion p).Coprime d then (1:ℝ) else 0
  let loss := fun d : ℕ => ∑ p ∈ pool, if (companion p).Coprime d then (0:ℝ) else 1
  have loss0 (d : ℕ) : 0 ≤ loss d := sum_nonneg (fun p _ => by split_ifs <;> norm_num)
  have partition (d : ℕ) : units d + loss d = (pool.card : ℝ) := by
    dsimp [units,loss]
    rw [← sum_add_distrib]
    calc _ = ∑ _p ∈ pool, (1:ℝ) := by
           apply sum_congr rfl
           intro p _
           split_ifs <;> norm_num
         _ = _ := by simp
  change abs ((∑ d ∈ mods, (d.divisors.card:ℝ)^2 * abs (actual d-(pool.card:ℝ)/d.totient)) -
      ∑ d ∈ mods, (d.divisors.card:ℝ)^2 * abs (actual d-units d/(d.totient:ℝ))) ≤ _
  rw [← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s := mods) (t := Ioc 0 (R^2))
    (fun d hd => mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩)
    (fun d _ _ => mul_nonneg (abs_nonneg _) (loss0 d)))
  apply sum_le_sum
  intro d hd
  have hd' := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
  have sf := (sieveProduct_squarefree Q R).squarefree_of_dvd hd'
  have wp : 0 ≤ SGSwitchWeightEnvelope.weight d := by
    simp only [SGSwitchWeightEnvelope.weight,if_pos sf]
    positivity
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg wp]
  change _ ≤ SGSwitchWeightEnvelope.weight d * loss d
  rw [SGSwitchWeightEnvelope.weight, if_pos sf]
  have e := abs_abs_sub_abs_le (actual d-(pool.card:ℝ)/d.totient) (actual d-units d/d.totient)
  have inner : (actual d-(pool.card:ℝ)/d.totient) - (actual d-units d/d.totient) =
      -(loss d/(d.totient:ℝ)) := by rw [← partition d]; ring
  rw [inner, abs_neg, abs_of_nonneg (div_nonneg (loss0 d) (Nat.cast_nonneg _))] at e
  calc
    _ ≤ (d.divisors.card:ℝ)^2 * (loss d / d.totient) :=
      mul_le_mul_of_nonneg_left e (sq_nonneg _)
    _ = _ := by ring

end SophieGermain

namespace SophieGermain

open Filter Asymptotics

/-- Changing between the full raw mass and its coprime part costs
little-o of the window's natural scale in the actual switched sieve. -/
theorem switchRemainder_unit_isLittleO (v : (X : ℕ) → Window X) (Q c R : ℕ → ℕ)
    (high : ℕ → Bool) (hR : ∀ᶠ X in atTop, (R X)^2 ≤ cap X) :
    (fun X => let pool := switchPool (v X) (Q X) (c X) (high X)
              switchRemainder pool (Q X) (R X) pool.card - unitSwitchRemainder pool (Q X) (R X))
      =o[atTop] (fun X => (((v X).hi-(v X).lo:ℕ):ℝ)/(Real.log (cap X:ℝ))^2) := by
  apply IsBigO.trans_isLittleO _ (weightedNonunitLoss_isLittleO v Q c (fun X => (R X)^2) high hR)
  apply Asymptotics.isBigO_of_le
  intro X
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (switchRemainder_unit_difference (switchPool (v X) (Q X) (c X) (high X)) (Q X) (R X)).trans
    (le_abs_self (weightedNonunitLoss (v X) (Q X) (c X) (high X) ((R X)^2)))

end SophieGermain

namespace SophieGermain

/-- Aggregate numerical data for six one-mark semiprime rows per unit
of scale. This models only counts; it asserts no arithmetic realization. -/
def semiprimeOnlyCounts (k : ℕ) : Counts :=
  ⟨6*k,6*k,0,0,0,6*k,0⟩

/-- All four rounded component inequalities and both switching upper
bounds permit zero prime rows at every integer scale. -/
theorem component_bounds_allow_zero (k : ℕ) :
    let c := semiprimeOnlyCounts k
    sieveBase * k ≤ (c.rough:ℝ) ∧
    (c.marked:ℝ)/2 ≤ markedLoss * k ∧
    (c.tripleOne:ℝ)/2 ≤ oneLoss * k ∧
    (c.tripleZero:ℝ) ≤ zeroLoss * k ∧
    (c.semiA:ℝ) ≤ (4 * Real.log (181/19)) * k ∧
    (c.semiB:ℝ) ≤ (4 * Real.log (11/5)) * k ∧
    c.prime = 0 ∧ c.W = 3*k ∧ c.Ew = 3*k := by
  have l := Real.sum_range_le_log_div (x := (81:ℝ)/100) (by norm_num) (by norm_num) 1
  norm_num [Finset.sum_range_succ] at l
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hA := mul_le_mul_of_nonneg_right (show (6:ℝ) ≤ 4*Real.log (181/19) by linarith only [l]) hk
  have hB := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 11/5))) hk
  simp only [semiprimeOnlyCounts, Counts.W, Counts.Ew, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero,
    zero_add,add_zero,zero_div, sieveBase,markedLoss,oneLoss,zeroLoss, true_and]
  exact ⟨by linarith,by linarith,by positivity,by positivity,hA,hB,by ring,by ring⟩

end SophieGermain

/-! The conditional implication from Sophie Germain primes congruent to 3
modulo 4 to composite Mersenne numbers with prime exponent. -/

namespace SGMersenne

private theorem factor_smaller {p : ℕ} (h : 3 < p) : 2*p+1 < 2^p-1 := by
  have hb (k : ℕ) : 2*(k+4)+2 < 2^(k+4) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+4 = (k+4)+1 by omega, pow_succ]
      omega
  obtain ⟨k, he⟩ := Nat.exists_eq_add_of_le (show 4 ≤ p by omega)
  have hi := hb k
  rw [he,Nat.add_comm 4 k]
  omega

/-- The supplementary law for 2 and Euler's criterion force the stated
divisor whenever 2p+1 is prime and p ≡ 3 modulo 4. -/
theorem companion_dvd {p : ℕ} (hm : p % 4 = 3) (hq : (2*p+1).Prime) :
    2*p+1 ∣ 2^p-1 := by
  let q := 2*p+1
  letI : Fact q.Prime := ⟨hq⟩
  have h7 : q % 8 = 7 := by dsimp [q]; omega
  have hq2 : q ≠ 2 := by omega
  have hsq : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr h7)
  have h2 : (2 : ZMod q) ≠ 0 := by
    change ¬((2:ℕ) : ZMod q) = 0
    rw [ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have he := (ZMod.euler_criterion q h2).mp hsq
  have heq : q / 2 = p := by dsimp [q]; omega
  rw [heq] at he
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  rw [Nat.cast_sub (Nat.one_le_pow p 2 (by decide)), Nat.cast_pow, Nat.cast_two,
    Nat.cast_one, he, sub_self]

/-- At prime exponent p>3 in the prescribed class, the companion is a
nontrivial proper divisor of the Mersenne number. -/
theorem proper_factor {p : ℕ} (h : 3 < p) (hm : p % 4 = 3) (hq : (2*p+1).Prime) :
    1 < 2*p+1 ∧ 2*p+1 ∣ 2^p-1 ∧ 2*p+1 < 2^p-1 ∧ ¬ (2^p-1).Prime := by
  have hd := companion_dvd hm hq
  have hlt := factor_smaller h
  refine ⟨hq.one_lt,hd,hlt,?_⟩
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with hone | heq
  · exact hq.ne_one hone
  · exact hlt.ne heq

/-- Infinitely many pairs in this residue class imply infinitely many
distinct composite Mersenne values with prime exponent. -/
theorem infinitely_many_composites
    (hpairs : {p : ℕ | p.Prime ∧ p % 4 = 3 ∧ (2*p+1).Prime}.Infinite) :
    {m : ℕ | ∃ p : ℕ, p.Prime ∧ m = 2^p-1 ∧ 1 < m ∧ ¬ m.Prime}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p,hp,hn⟩ := hpairs.exists_gt (max N 3)
  obtain ⟨hp,hm,hq⟩ := hp
  have hg : 3 < p := (le_max_right _ _).trans_lt hn
  obtain ⟨h1,_,hlt,hcomp⟩ := proper_factor hg hm hq
  exact ⟨2^p-1, ⟨p,hp,rfl,h1.trans hlt,hcomp⟩, by
    have := (le_max_left _ _).trans_lt hn
    omega⟩

end SGMersenne

namespace SGFactorRoots

open Finset

def polynomial (r u : ℕ) : ℕ := (2*u+1) * (r*u+(r-1)/2)

def Root {d : ℕ} (r : ℕ) (x : ZMod d) : Prop :=
  (2*x+1)*((r:ZMod d)*x+((r-1)/2:ℕ)) = 0

noncomputable def rho (r d : ℕ) : ℕ := Nat.card {x : ZMod d // Root r x}

/-- For odd r, the affine permutation x ↦ rx+(r−1)/2 identifies the
factor-sieve roots with the original two-form roots. -/
theorem rho_eq (r d : ℕ) (hr : Odd r) (hc : r.Coprime d) : rho r d = SGTwoRoots.rho d := by
  let b : ℕ := (r-1)/2
  have he : 2*b+1 = r := by obtain ⟨k,hk⟩ := hr; dsimp [b]; omega
  have hm : 2*(b:ZMod d)+1 = (r:ZMod d) := by
    simpa using congrArg (fun n : ℕ => (n:ZMod d)) he
  let U := ZMod.unitOfCoprime r hc
  let e : ZMod d ≃ ZMod d := U.mulLeft.trans (Equiv.addRight (b:ZMod d))
  have eapply (x : ZMod d) : e x = (r:ZMod d)*x+b := by
    change (↑(ZMod.unitOfCoprime r hc):ZMod d)*x+b = _
    rw [ZMod.coe_unitOfCoprime]
  have hroot (x : ZMod d) : Root r x ↔ SGTwoRoots.Root (e x) := by
    rw [eapply]
    change (2*x+1)*(r*x+b) = 0 ↔ (r*x+b)*(2*(r*x+b)+1) = 0
    have hp : (r*x+b)*(2*(r*x+b)+1) = (r:ZMod d)*((2*x+1)*(r*x+b)) := by
      rw [show 2*((r:ZMod d)*x+b)+1 = (r:ZMod d)*(2*x+1) by
        calc
          _ = r*(2*x)+(2*b+1) := by ring
          _ = _ := by rw [hm]; ring]
      ring
    rw [hp, ((ZMod.isUnit_iff_coprime r d).mpr hc).mul_right_eq_zero]
  exact Nat.card_congr (e.subtypeEquiv hroot)

theorem rho_squarefree (r d : ℕ) (hr : Odd r) (hc : r.Coprime d)
    (hsf : Squarefree d) (hd : ¬2 ∣ d) : rho r d = 2^d.primeFactors.card :=
  (rho_eq r d hr hc).trans (SGTwoRoots.rho_squarefree hsf hd)

theorem one_class (A B v d : ℕ) (hAB : A ≤ B) (hd : 0 < d) :
    |(((Ioc A B).filter (fun n => n ≡ v [MOD d])).card : ℝ) -
      ((B-A:ℕ):ℝ)/d| ≤ 1 := by
  let x : ℚ := ((A:ℚ)-v)/d
  let y : ℚ := ((B:ℚ)-v)/d
  have hxy : x ≤ y := by dsimp [x,y]; gcongr
  have h := Nat.Ioc_filter_modEq_card A B hd v
  change (((Ioc A B).filter (fun n => n ≡ v [MOD d])).card : ℤ) =
    max (⌊y⌋-⌊x⌋) 0 at h
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hxy))] at h
  have hc : ((((Ioc A B).filter (fun n => n ≡ v [MOD d])).card:ℕ):ℚ) =
      (⌊y⌋:ℚ)-(⌊x⌋:ℚ) := by exact_mod_cast h
  have he : ((B-A:ℕ):ℚ)/d = y-x := by rw [Nat.cast_sub hAB]; dsimp [x,y]; ring
  have herr : |(((Ioc A B).filter (fun n => n ≡ v [MOD d])).card : ℚ) -
      ((B-A:ℕ):ℚ)/d| ≤ 1 := by
    rw [hc,he,abs_le]
    constructor <;> linarith [Int.floor_le x, Int.floor_le y,
      Int.lt_floor_add_one x, Int.lt_floor_add_one y]
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one]
    using (Rat.cast_le (K := ℝ)).mpr herr

/-- Counting factor-sieve roots in an interval costs at most one per
residue class, uniformly in the multiplier and in the endpoints. -/
theorem interval_discrepancy (A B r d : ℕ) (hAB : A ≤ B) (hd : 0 < d) :
    |(((Ioc A B).filter (fun u => d ∣ polynomial r u)).card : ℝ) -
      (rho r d:ℝ)*((B-A:ℕ):ℝ)/d| ≤ rho r d := by
  classical
  letI : NeZero d := ⟨hd.ne'⟩
  let z : Finset (ZMod d) := univ.filter (Root r)
  let c (v : ZMod d) : ℝ := (((Ioc A B).filter (fun n => n ≡ v.val [MOD d])).card:ℝ)
  let L : ℝ := ((B-A:ℕ):ℝ)/d
  have hz : z.card = rho r d := by rw [rho, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have he (n : ℕ) (v : ZMod d) : n ≡ v.val [MOD d] ↔ (n : ZMod d) = v := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  have pol (n : ℕ) : Root r (n : ZMod d) ↔ d ∣ polynomial r n := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [Root,polynomial]
  have hsum : (((Ioc A B).filter (fun u => d ∣ polynomial r u)).card : ℝ) = ∑ v ∈ z, c v := by
    calc
      _ = ∑ n ∈ Ioc A B, (if d ∣ polynomial r n then (1:ℝ) else 0) := by
        rw [← Finset.sum_filter]; simp
      _ = ∑ n ∈ Ioc A B, ∑ v ∈ z, if (n : ZMod d) = v then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro n _
        simp [z,pol]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        simp only [c, ← he]
        rw [← Finset.sum_filter]; simp
  have hmain : (rho r d:ℝ)*((B-A:ℕ):ℝ)/d = ∑ _v ∈ z, L := by simp [L,hz,mul_div_assoc]
  rw [hsum, hmain, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ z, |c v-L| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ z, (1:ℝ) := Finset.sum_le_sum fun v _ => one_class A B v.val d hAB hd
    _ = _ := by simp [hz]

theorem squarefree_discrepancy (A B r d : ℕ) (hAB : A ≤ B) (hr : Odd r) (hc : r.Coprime d)
    (hsf : Squarefree d) (hd : ¬2 ∣ d) :
    |(((Ioc A B).filter (fun u => d ∣ polynomial r u)).card : ℝ) -
      (2:ℝ)^d.primeFactors.card *((B-A:ℕ):ℝ)/d| ≤ 2^d.primeFactors.card := by
  simpa [rho_squarefree r d hr hc hsf hd] using
    interval_discrepancy A B r d hAB (Nat.pos_of_ne_zero hsf.ne_zero)

end SGFactorRoots

namespace SGFactorSieve

open Finset SophieGermain SGTwoSieve

def affine (r u : ℕ) : ℕ := r*u+(r-1)/2

private theorem affine_injective (r : ℕ) (hr : 0 < r) : Function.Injective (affine r) := by
  intro u v h
  exact Nat.eq_of_mul_eq_mul_left hr (Nat.add_right_cancel h)

private theorem factor_identity (r u : ℕ) (hr : Odd r) :
    pairProduct (affine r u) = r*SGFactorRoots.polynomial r u := by
  have half : 2*((r-1)/2)+1 = r := by obtain ⟨k,hk⟩ := hr; omega
  have h : 2*(affine r u)+1 = r*(2*u+1) := by
    unfold affine
    calc
      _ = 2*(r*u)+(2*((r-1)/2)+1) := by ring
      _ = _ := by rw [half]; ring
  rw [pairProduct,h]
  unfold affine SGFactorRoots.polynomial
  ring

private theorem large_prime_unit {R p : ℕ} (hp : p.Prime) (hlt : R < p) :
    (sieveProduct 2 R).Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hm := (prime_dvd_sieveProduct 2 R hp).mp hd
  have := mem_range.mp (mem_filter.mp hm).1
  omega

/-- Sieve the affine image of an interval. A prime multiplier above
the cutoff is a unit modulo every divisor occurring in the sieve. -/
theorem affine_survivor_upper (A B r R : ℕ) (hAB : A ≤ B) (hr : r.Prime)
    (ho : Odd r) (hR : 1 ≤ R) (hlt : R < r) :
    (((Ioc A B).filter fun u => (sieveProduct 2 R).Coprime
      (SGFactorRoots.polynomial r u)).card : ℝ) ≤
      ((B-A:ℕ):ℝ) / denominator (sieveProduct 2 R) R + (R:ℝ)^8 := by
  let P := sieveProduct 2 R
  have sP : Squarefree P := sieveProduct_squarefree 2 R
  have oddP : ¬2 ∣ P := fun hd =>
    (mem_filter.mp ((prime_dvd_sieveProduct 2 R Nat.prime_two).mp hd)).2.2.1 rfl
  have hPr : P.Coprime r := large_prime_unit hr hlt
  let F := affine r
  have inj : Function.Injective F := affine_injective r hr.pos
  have hprod (u : ℕ) : pairProduct (F u) = r*SGFactorRoots.polynomial r u :=
    factor_identity r u ho
  have hh (d : ℕ) (hd : d ∈ P.divisors) :
      |((((Ioc A B).image F).filter fun m => d ∣ pairProduct m).card : ℝ) -
        (2:ℝ)^d.primeFactors.card / d * ((Ioc A B).image F).card| ≤ d := by
    have dvd := (Nat.mem_divisors.mp hd).1
    have sf := sP.squarefree_of_dvd dvd
    have od : ¬2 ∣ d := fun h => oddP (h.trans dvd)
    have hrd : d.Coprime r := hPr.coprime_dvd_left dvd
    have hdvd (u : ℕ) : d ∣ pairProduct (F u) ↔ d ∣ SGFactorRoots.polynomial r u := by
      rw [hprod, hrd.dvd_mul_left]
    have hcnt : (2:ℝ)^d.primeFactors.card ≤ d := by
      exact_mod_cast ((SGTwoRoots.rho_squarefree sf od) ▸
        SGTwoRoots.rho_le d (Nat.pos_of_mem_divisors hd))
    rw [filter_image, card_image_of_injective _ inj, card_image_of_injective _ inj, Nat.card_Ioc]
    simp only [hdvd,div_mul_eq_mul_div]
    exact (SGFactorRoots.squarefree_discrepancy A B r d hAB ho hrd.symm sf od).trans hcnt
  have hs := survivor_upper ((Ioc A B).image F) P R sP oddP hR hh
  rw [filter_image, card_image_of_injective _ inj, card_image_of_injective _ inj, Nat.card_Ioc] at hs
  have he : ((Ioc A B).filter fun u => P.Coprime (pairProduct (F u))) =
      ((Ioc A B).filter fun u => P.Coprime (SGFactorRoots.polynomial r u)) := by
    apply filter_congr
    intro u _
    rw [hprod, Nat.coprime_mul_iff_right, and_iff_right hPr]
  rw [he] at hs
  exact hs

/-- Counts actual simultaneous primes throughout any interval to the
right of its length, with a constant independent of the multiplier. -/
theorem affine_prime_pair_upper_wide (C Y r : ℕ) (hY : 2 ≤ Y) (hC : Y ≤ 2*C+2)
    (hr : r.Prime) (ho : Odd r) (hsize : (4*Y+1)^19 ≤ r^200) :
    (((Ioc C (C+Y)).filter fun u => (2*u+1).Prime ∧ (affine r u).Prime).card : ℝ) ≤
      9232*(Y:ℝ)/(Real.log (Y:ℝ))^2 := by
  obtain ⟨T,hT,hTY,hcap,hcalc⟩ := SGDyadicCutoff.exists_integer_cutoff hY (le_refl Y)
  let R := T^2
  have hR : 1 ≤ R := Nat.one_le_pow _ _ hT
  have hlt : R < r := by
    by_contra! hh
    exact (hcap.trans_le hsize).not_ge (Nat.pow_le_pow_left hh 200)
  have hc : ((Ioc C (C+Y)).filter fun u => (2*u+1).Prime ∧ (affine r u).Prime) ⊆
      ((Ioc C (C+Y)).filter fun u => (sieveProduct 2 R).Coprime (SGFactorRoots.polynomial r u)) := by
    intro u hu
    obtain ⟨hI,hs,hp⟩ := mem_filter.mp hu
    have hRu : R < 2*u+1 := by have := (mem_Ioc.mp hI).1; change R ≤ Y at hTY; omega
    have hpu : 2*u+1 ≤ affine r u := by
      unfold affine
      have hr3 : 3 ≤ r := by obtain ⟨k,hk⟩ := ho; have := hr.two_le; omega
      exact Nat.add_le_add (Nat.mul_le_mul_right u (by omega)) (by omega)
    exact mem_filter.mpr ⟨hI, (large_prime_unit hs hRu).mul_right
      (large_prime_unit hp (hRu.trans_le hpu))⟩
  have hs := affine_survivor_upper C (C+Y) r R (by omega) hr ho hR hlt
  rw [Nat.add_sub_cancel_left] at hs
  have hlog : 0 < Real.log ((T:ℝ)+1) := Real.log_pos (by exact_mod_cast (by omega : 1 < T+1))
  have hden := interval_denominator_log_square T
  let G := denominator (sieveProduct 2 R) R
  change _ ≤ 9*G at hden
  have hG : 0 < G := by nlinarith only [hden, sq_pos_of_pos hlog]
  have hm : (Y:ℝ)/G ≤ 9*(Y:ℝ)/(Real.log ((T:ℝ)+1))^2 := by
    apply (div_le_div_iff₀ hG (sq_pos_of_pos hlog)).mpr
    linarith only [mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg (α:=ℝ) Y)]
  exact (show (_:ℝ) ≤ _ by exact_mod_cast Finset.card_le_card hc).trans
    (hs.trans ((add_le_add_left hm _).trans hcalc))

theorem affine_prime_pair_upper (C Y r : ℕ) (hY : 2 ≤ Y) (hC : Y ≤ C)
    (hr : r.Prime) (ho : Odd r) (hsize : (4*Y+1)^19 ≤ r^200) :
    (((Ioc C (C+Y)).filter fun u => (2*u+1).Prime ∧ (affine r u).Prime).card : ℝ) ≤
      9232*(Y:ℝ)/(Real.log (Y:ℝ))^2 :=
  affine_prime_pair_upper_wide C Y r hY (by omega) hr ho hsize

end SGFactorSieve

namespace SGFactorWindow

/-- The index endpoints for a fixed odd multiplier. -/
def endpoint (A r : ℕ) := (A-(r-1)/2)/r

/-- The number of possible odd cofactors in the input interval. -/
def width (A B r : ℕ) := endpoint B r - endpoint A r

theorem endpoint_spec (A r : ℕ) (hr : 0 < r) (hA : (r-1)/2 ≤ A) :
    endpoint A r*r+(r-1)/2 ≤ A ∧ A < (endpoint A r+1)*r+(r-1)/2 := by
  let n := A-(r-1)/2
  have hlow := Nat.div_mul_le_self n r
  have hhigh := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self (n/r))
  change n/r*r+(r-1)/2 ≤ A ∧ A < (n/r+1)*r+(r-1)/2
  dsimp [n] at *
  omega

theorem width_approx (A B r : ℕ) (hr : 0 < r) (hA : (r-1)/2 ≤ A) (hAB : A ≤ B) :
    width A B r*r < B-A+r ∧ B-A < (width A B r+1)*r := by
  have hm : endpoint A r ≤ endpoint B r := Nat.div_le_div_right (Nat.sub_le_sub_right hAB _)
  obtain ⟨ha,ha'⟩ := endpoint_spec A r hr hA
  obtain ⟨hb,hb'⟩ := endpoint_spec B r hr (hA.trans hAB)
  have he : endpoint B r*r = width A B r*r+endpoint A r*r := by
    rw [← Nat.add_mul, width, Nat.sub_add_cancel hm]
  simp only [Nat.add_mul,Nat.one_mul] at ha' hb' ⊢
  omega

/-- On a full dyad, all possible smaller factors have polynomially long cofactor windows. -/
theorem dyadic_geometry (X r : ℕ) (hX : 65536 ≤ X) (hr : 0 < r) (hsmall : r^2 ≤ 4*X+1) :
    let Y := width X (2*X) r
    (r-1)/2 ≤ X ∧ 2 ≤ Y ∧ Y ≤ endpoint X r + 2 ∧ X ≤ Y^4 ∧ Y*r ≤ 2*X := by
  have hrX : r ≤ X := by by_contra! h; nlinarith [Nat.mul_self_le_mul_self h.le]
  have hbase : (r-1)/2 ≤ X := by omega
  obtain ⟨hY,hY'⟩ := width_approx X (2*X) r hr hbase (by omega)
  let Y := width X (2*X) r
  change Y*r < 2*X-X+r at hY
  change 2*X-X < (Y+1)*r at hY'
  rw [show 2*X-X = X by omega] at hY hY'
  have hs : X ≤ 5*(Y+1)^2 := by
    have h := Nat.mul_self_le_mul_self hY'.le
    have hx : r^2 ≤ 5*X := by omega
    have hz : ((Y+1)*r)*((Y+1)*r) = (Y+1)^2*r^2 := by ring
    rw [hz] at h
    have hz' := h.trans (Nat.mul_le_mul_left ((Y+1)^2) hx)
    rw [show (Y+1)^2*(5*X) = (5*(Y+1)^2)*X by ring] at hz'
    exact Nat.le_of_mul_le_mul_right hz' (by omega)
  have hmin : 4 ≤ Y := by
    by_contra! h
    have hz := Nat.pow_le_pow_left (show Y+1 ≤ 4 by omega) 2
    omega
  have hy4 : X ≤ Y^4 := by
    apply hs.trans
    have hm : 3*(Y+1) ≤ Y^2 := by nlinarith [Nat.mul_le_mul_left Y hmin]
    have hm' := Nat.mul_self_le_mul_self hm
    nlinarith only [hm', show 0 ≤ (Y+1)^2 by positivity]
  obtain ⟨_,hc⟩ := endpoint_spec X r hr hbase
  have hc' : X < (endpoint X r+2)*r := by
    have hk : (r-1)/2 < r := by omega
    rw [show endpoint X r+2 = (endpoint X r+1)+1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  have hwidth : Y ≤ endpoint X r+2 := by
    by_contra! h
    have hz := Nat.mul_le_mul_right r (show endpoint X r + 3 ≤ Y by omega)
    rw [show endpoint X r+3 = (endpoint X r+2)+1 by omega, Nat.add_mul,Nat.one_mul] at hz
    omega
  exact ⟨hbase,show 2 ≤ Y by omega,hwidth,hy4,show Y*r ≤ 2*X by omega⟩

end SGFactorWindow

namespace SGFactorWindow

open Finset

/-- Prime inputs in the original window with a designated divisor and a prime cofactor. -/
def rows (A B r : ℕ) : Finset ℕ :=
  (Ioc A B).filter fun p => p.Prime ∧ r ∣ 2*p+1 ∧ ((2*p+1)/r).Prime

/-- The change of variables `2*p+1 = r*(2*u+1)` is exact even at both endpoints. -/
theorem rows_image (A B r : ℕ) (hr : Odd r) (hA : (r-1)/2 ≤ A) :
    rows A B r = (((Ioc ((A-(r-1)/2)/r) ((B-(r-1)/2)/r)).filter
      fun u => (2*u+1).Prime ∧ (r*u+(r-1)/2).Prime).image fun u => r*u+(r-1)/2) := by
  obtain ⟨k,hk⟩ := hr
  have hpos : 0 < r := by omega
  have hoff : (r-1)/2 = k := by omega
  have hcomp (u : ℕ) : 2*(r*u+k)+1 = r*(2*u+1) := by rw [hk]; ring
  rw [hoff] at hA ⊢
  ext p
  simp only [rows, mem_filter, mem_Ioc, mem_image]
  constructor
  · rintro ⟨⟨hl,hu⟩,hp,hd,hq⟩
    obtain ⟨s,hs⟩ := hd
    have hsDiv : (2*p+1)/r = s := by rw [hs, Nat.mul_div_cancel_left _ hpos]
    have hodd : s % 2 = 1 := by
      have hm := congrArg (fun n : ℕ => n % 2) hs
      simpa [Nat.mul_mod, Nat.add_mod, hk] using hm.symm
    let u := s/2
    have hs' : 2*u+1 = s := by dsimp [u]; omega
    have heq : r*u+k = p := by
      have hm := hcomp u
      rw [hs', ← hs] at hm
      omega
    refine ⟨u,⟨⟨(Nat.div_lt_iff_lt_mul hpos).mpr ?_,(Nat.le_div_iff_mul_le hpos).mpr ?_⟩,?_,?_⟩,heq⟩
    · rw [Nat.mul_comm]; omega
    · rw [Nat.mul_comm]; omega
    · rwa [hs', ← hsDiv]
    · rwa [heq]
  · rintro ⟨u,⟨⟨hl,hu⟩,hs,hp⟩,rfl⟩
    have hl' := (Nat.div_lt_iff_lt_mul hpos).mp hl
    have hu' := (Nat.le_div_iff_mul_le hpos).mp hu
    rw [Nat.mul_comm] at hl' hu'
    have hB : k ≤ B := by
      by_contra! h
      have : B-k = 0 := by omega
      rw [this] at hu'
      omega
    refine ⟨⟨by omega,by omega⟩,hp,⟨2*u+1,hcomp u⟩,?_⟩
    rwa [hcomp, Nat.mul_div_cancel_left _ hpos]

theorem rows_card (A B r : ℕ) (hr : Odd r) (hA : (r-1)/2 ≤ A) :
    (rows A B r).card = ((Ioc ((A-(r-1)/2)/r) ((B-(r-1)/2)/r)).filter
      fun u => (2*u+1).Prime ∧ (r*u+(r-1)/2).Prime).card := by
  rw [rows_image A B r hr hA]
  apply card_image_of_injective
  intro u v h
  exact Nat.eq_of_mul_eq_mul_left (by obtain ⟨k,hk⟩ := hr; omega : 0 < r) (Nat.add_right_cancel h)

end SGFactorWindow

namespace SGFactorWindow

open Finset

/-- A specified rough prime factor admits at most the displayed number of genuine prime inputs
with prime cofactor. The multiplier runs all the way up to the square-root cutoff. -/
theorem dyadic_factor_upper (X r : ℕ) (hX : 65536 ≤ X) (hr : r.Prime) (ho : Odd r)
    (hrough : (4*X+1)^19 ≤ r^200) (hsmall : r^2 ≤ 4*X+1) :
    ((rows X (2*X) r).card : ℝ) ≤ (295424*(X:ℝ)/Real.log (X:ℝ)^2)/r := by
  let Y := width X (2*X) r
  let C := endpoint X r
  obtain ⟨hbase,hY,hC,hpow,hmul⟩ := dyadic_geometry X r hX hr.pos hsmall
  change 2 ≤ Y at hY
  change Y ≤ C+2 at hC
  change X ≤ Y^4 at hpow
  change Y*r ≤ 2*X at hmul
  have hYX : Y ≤ X := by have := Nat.mul_le_mul_left Y hr.two_le; omega
  have hsize := (Nat.pow_le_pow_left (show 4*Y+1 ≤ 4*X+1 by omega) 19).trans hrough
  have hu := SGFactorSieve.affine_prime_pair_upper_wide C Y r hY (by omega) hr ho hsize
  have he : C+Y = endpoint (2*X) r := Nat.add_sub_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right (by omega : X ≤ 2*X) _))
  rw [he] at hu
  rw [rows_card X (2*X) r ho hbase]
  apply hu.trans
  have hYR : (1:ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
  have hXR : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlog := Real.log_le_log (by linarith : 0 < (X:ℝ)) (show (X:ℝ) ≤ (Y:ℝ)^4 by exact_mod_cast hpow)
  rw [Real.log_pow] at hlog
  have hlog' : Real.log (X:ℝ)^2 ≤ 16*Real.log (Y:ℝ)^2 := by
    have hs := mul_self_le_mul_self (Real.log_pos hXR).le hlog
    norm_num at hs
    nlinarith only [hs]
  have hrR : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have hm : (Y:ℝ)*r ≤ 2*X := by exact_mod_cast hmul
  rw [le_div_iff₀ hrR, div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos (Real.log_pos hYR)) (sq_pos_of_pos (Real.log_pos hXR))]
  nlinarith only [mul_le_mul_of_nonneg_left hlog' (show 0 ≤ (Y:ℝ)*r by positivity), mul_le_mul_of_nonneg_right hm (sq_nonneg (Real.log (Y:ℝ)))]

/-- Any chosen set of smaller rough prime factors has a budget proportional to its reciprocal
sum, counting distinct actual prime inputs once even if two selected factors both divide a companion. -/
theorem reciprocal_budget (X : ℕ) (D : Finset ℕ) (hX : 65536 ≤ X)
    (hD : ∀ r ∈ D, r.Prime ∧ Odd r ∧ (4*X+1)^19 ≤ r^200 ∧ r^2 ≤ 4*X+1) :
    ((D.biUnion (rows X (2*X))).card : ℝ) ≤
      (295424*(X:ℝ)/Real.log (X:ℝ)^2) * ∑ r ∈ D, (1:ℝ)/r := by
  calc
    _ ≤ ∑ r ∈ D, ((rows X (2*X) r).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ r ∈ D, (295424*(X:ℝ)/Real.log (X:ℝ)^2)/r := by
      apply sum_le_sum
      intro r h
      obtain ⟨hp,ho,hlo,hhi⟩ := hD r h
      exact dyadic_factor_upper X r hX hp ho hlo hhi
    _ = _ := by simp [Finset.mul_sum, div_eq_mul_inv]

end SGFactorWindow

namespace SGFactorSupport

open Finset SophieGermain

/-- Actual squarefree, two-prime companion rows in the specified progression and window. -/
def semiprimeRows {X : ℕ} (v : Window X) (Q c : ℕ) : Finset ℕ :=
  (SophieGermain.rows v Q c).filter (fun p => (factors p).length = 2)

/-- Nat.primeFactorsList is in increasing order. On a semiprime row the
first entry exists and is therefore its smaller prime factor. -/
def smallerFactor (p : ℕ) : ℕ := (factors p).headD 0

def active {X : ℕ} (v : Window X) (Q c : ℕ) : Finset ℕ :=
  (semiprimeRows v Q c).image smallerFactor

theorem factor_data {X p : ℕ} (v : Window X) (Q c : ℕ)
    (hp : p ∈ semiprimeRows v Q c) :
    (smallerFactor p).Prime ∧ Odd (smallerFactor p) ∧
      (4*X+1)^19 ≤ (smallerFactor p)^200 ∧
      (smallerFactor p)^2 ≤ 4*X+1 ∧
      p ∈ SGFactorWindow.rows X (2*X) (smallerFactor p) := by
  obtain ⟨hrow,hlen⟩ := mem_filter.mp hp
  obtain ⟨hi, hpr, _, _, hrough⟩ := mem_filter.mp hrow
  obtain ⟨r,s,hrs⟩ := List.length_eq_two.mp hlen
  have hr : r ∈ factors p := by simp [hrs]
  have hs : s ∈ factors p := by simp [hrs]
  have hrp : r.Prime := Nat.prime_of_mem_primeFactorsList hr
  have hsp : s.Prime := Nat.prime_of_mem_primeFactorsList hs
  have hprod := Nat.prod_primeFactorsList (n := companion p) (by simp [companion])
  change (factors p).prod = companion p at hprod
  have he : r*s = 2*p+1 := by simpa [hrs,companion] using hprod
  have hsort := (Nat.primeFactorsList_sorted (companion p)).pairwise
  change (factors p).Pairwise (· ≤ ·) at hsort
  have hle : r ≤ s := by simpa [hrs] using hsort
  have heq : smallerFactor p = r := by simp [smallerFactor,hrs]
  rw [heq]
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
  have hodd : Odd r := by
    apply hrp.odd_of_ne_two
    intro he2
    rw [he2] at he
    omega
  refine ⟨hrp,hodd,hrough _ hr,?_,?_⟩
  · have hmul := Nat.mul_le_mul_left r hle
    have hupper := hhi.trans v.right
    rw [sq]
    omega
  · apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨v.left.trans_lt hlo,hhi.trans v.right⟩,hpr,?_,?_⟩
    · exact ⟨s,he.symm⟩
    · rwa [← he,Nat.mul_div_cancel_left _ hrp.pos]

theorem Ew_le_semiprimeRows {X : ℕ} (v : Window X) (Q c : ℕ) :
    (counts v Q c).Ew ≤ (semiprimeRows v Q c).card := by
  let T := counts v Q c
  have hA : T.semiA = (semiprimeRows v Q c).card := by
    change (∑ p ∈ SophieGermain.rows v Q c, if (factors p).length = 2 then 1 else 0) = _
    rw [← Finset.sum_filter]
    simp [semiprimeRows]
  have hB : T.semiB ≤ T.semiA := by
    change (∑ p ∈ SophieGermain.rows v Q c, if (factors p).length = 2 ∧ marks X p = 0 then 1 else 0) ≤
        ∑ p ∈ SophieGermain.rows v Q c, if (factors p).length = 2 then 1 else 0
    apply Finset.sum_le_sum
    intro p _
    split_ifs <;> omega
  change (T.semiA + (T.semiB : ℝ))/2 ≤ _
  have hB' : (T.semiB : ℝ) ≤ T.semiA := by exact_mod_cast hB
  rw [← hA]
  linarith

theorem Ew_reciprocal_budget {X : ℕ} (v : Window X) (Q c : ℕ) (hX : 65536 ≤ X) :
    (counts v Q c).Ew ≤ (295424 * (X : ℝ) / Real.log (X : ℝ)^2) *
      ∑ r ∈ active v Q c, (1:ℝ)/r := by
  apply (Ew_le_semiprimeRows v Q c).trans
  let D := active v Q c
  have hcover : semiprimeRows v Q c ⊆ D.biUnion (SGFactorWindow.rows X (2*X)) := by
    intro p hp
    exact mem_biUnion.mpr ⟨smallerFactor p,mem_image_of_mem _ hp,
      (factor_data v Q c hp).2.2.2.2⟩
  apply le_trans (by exact_mod_cast Finset.card_le_card hcover)
    (SGFactorWindow.reciprocal_budget X D hX ?_)
  intro r hr
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
  obtain ⟨hr,ho,hl,hu,_⟩ := factor_data v Q c hp
  exact ⟨hr,ho,hl,hu⟩

/-- A sufficient finite comparison on actual smaller factors for a positive genuine count. -/
theorem genuine_of_small_support {X : ℕ} (v : Window X) (Q c : ℕ) (hX : 65536 ≤ X)
    (hgap : (295424*(X:ℝ)/Real.log (X:ℝ)^2) * ∑ r ∈ active v Q c, (1:ℝ)/r <
      (counts v Q c).W) : 0 < (counts v Q c).prime := by
  have he := Ew_reciprocal_budget v Q c hX
  unfold Counts.W at hgap
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz] at hgap
  simp only [Nat.cast_zero,zero_add] at hgap
  exact hgap.not_ge he

end SGFactorSupport

/-! Finite rectangle packing in a bipartite graph. -/

namespace SGGridPacking

open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The four edges of a complete two-by-two subgraph. -/
def IsRectangle (C : Finset (α × β)) : Prop :=
  ∃ a a' : α, ∃ b b' : β, a ≠ a' ∧ b ≠ b' ∧ C = (({a,a'} : Finset α) ×ˢ ({b,b'} : Finset β))

def Free (E : Finset (α × β)) : Prop := ∀ C, IsRectangle C → ¬C ⊆ E

theorem rectangle_card {C : Finset (α × β)} (h : IsRectangle C) : C.card = 4 := by
  obtain ⟨a,a',b,b',ha,hb,rfl⟩ := h
  simp [ha,hb]

/-- Ordered wedges centred at right vertices inject into ordered pairs of
distinct left vertices if the graph has no rectangle. -/
theorem free_edges_squared (U : Finset α) (V : Finset β) (E : Finset (α × β))
    (hE : E ⊆ U ×ˢ V) (hf : Free E) :
    E.card^2 ≤ V.card * (E.card + (U.card^2-U.card)) := by
  classical
  let f (b : β) := U.filter (fun a => (a,b) ∈ E)
  have hs : E.card = ∑ b ∈ V, (f b).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := V) (fun x hx => (mem_product.mp (hE hx)).2)]
    apply sum_congr rfl
    intro b _
    apply card_bij (fun x _ => x.1)
    · intro x hx
      obtain ⟨hx,hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_product.mp (hE hx)).1,hb ▸ hx⟩
    · intro x hx y hy he
      exact Prod.ext he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    · intro a ha
      exact ⟨(a,b),mem_filter.mpr ⟨(mem_filter.mp ha).2,rfl⟩,rfl⟩
  let W := V.sigma (fun b => (f b).offDiag)
  have hwedges : W.card ≤ U.offDiag.card := by
    apply card_le_card_of_injOn (fun (p : Σ _b : β, α × α) => p.2)
    · intro x hx
      exact offDiag_mono (filter_subset _ _) (mem_sigma.mp hx).2
    · rintro ⟨b,⟨a,a'⟩⟩ hb ⟨c,⟨u,u'⟩⟩ hc hpair
      change (a,a') = (u,u') at hpair
      cases hpair
      obtain ⟨hba,hba',haa⟩ := mem_offDiag.mp (mem_sigma.mp hb).2
      obtain ⟨hca,hca',_⟩ := mem_offDiag.mp (mem_sigma.mp hc).2
      have heq : b = c := by
        by_contra hbc
        apply hf (({a,a'} : Finset α) ×ˢ ({b,c} : Finset β)) ⟨a,a',b,c,haa,hbc,rfl⟩
        rintro ⟨y,z⟩ hyz
        obtain ⟨hy,hz⟩ := mem_product.mp hyz
        simp only [mem_insert,mem_singleton] at hy hz
        rcases hy with rfl|rfl <;> rcases hz with rfl|rfl
        · exact (mem_filter.mp hba).2
        · exact (mem_filter.mp hca).2
        · exact (mem_filter.mp hba').2
        · exact (mem_filter.mp hca').2
      subst c
      rfl
  have hsum : ∑ b ∈ V, (f b).card^2 = E.card + W.card := by
    rw [hs, show W.card = ∑ b ∈ V, (f b).offDiag.card from card_sigma .., ← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    rw [offDiag_card]
    cases he : (f b).card with
    | zero => decide
    | succ k => simp [sq,Nat.succ_mul,Nat.add_comm]
  calc
    _ = (∑ b ∈ V, (f b).card)^2 := by rw [hs]
    _ ≤ V.card * ∑ b ∈ V, (f b).card^2 := by
      simpa using (sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℕ)) (fun b => (f b).card))
    _ ≤ _ := by
      rw [hsum]
      simpa [sq] using Nat.mul_le_mul_left V.card (Nat.add_le_add_left hwedges E.card)

/-- The chosen rectangles and the residual graph partition the input edges. -/
structure IsPacking (E leftover : Finset (α × β)) (blocks : Finset (Finset (α × β))) : Prop where
  rectangles : ∀ C ∈ blocks, IsRectangle C
  separate : ∀ C ∈ blocks, ∀ D ∈ blocks, C ≠ D → Disjoint C D
  remainder_disjoint : Disjoint leftover (blocks.biUnion id)
  covers : leftover ∪ blocks.biUnion id = E

theorem exists_packing (E : Finset (α × β)) :
    ∃ leftover blocks, IsPacking E leftover blocks ∧ Free leftover := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases he : Free E
    · exact ⟨E,∅,⟨by simp,by simp,by simp,by simp⟩,he⟩
    · simp only [Free,not_forall,not_not] at he
      obtain ⟨C,hC,hCE⟩ := he
      have hne : C.Nonempty := Finset.card_pos.mp ((rectangle_card hC).symm ▸ (by decide : 0 < 4))
      obtain ⟨F,P,pack,hf⟩ := ih (E \ C) (Finset.sdiff_ssubset hCE hne)
      have hle : ∀ D ∈ P, D ⊆ E \ C := by
        intro D hD e he
        rw [← pack.covers]
        exact mem_union_right _ (mem_biUnion.mpr ⟨D,hD,he⟩)
      have hdis : ∀ D ∈ P, Disjoint C D := by
        intro D hD
        exact disjoint_left.mpr fun _ he hd => (mem_sdiff.mp (hle D hD hd)).2 he
      refine ⟨F,insert C P,⟨?_,?_,?_,?_⟩,hf⟩
      · intro D hD
        rcases mem_insert.mp hD with rfl|hD
        · exact hC
        · exact pack.rectangles D hD
      · intro D hD B hB hneDB
        rcases mem_insert.mp hD with hDC|hDP <;> rcases mem_insert.mp hB with hBC|hBP
        · exact (hneDB (hDC.trans hBC.symm)).elim
        · rw [hDC]; exact hdis _ hBP
        · rw [hBC]; exact (hdis _ hDP).symm
        · exact pack.separate _ hDP _ hBP hneDB
      · rw [biUnion_insert, id_eq, disjoint_union_right]
        refine ⟨disjoint_left.mpr ?_,pack.remainder_disjoint⟩
        intro e he hc
        have hh : e ∈ E \ C := pack.covers ▸ mem_union_left _ he
        exact (mem_sdiff.mp hh).2 hc
      · rw [biUnion_insert,id_eq,← union_assoc,union_comm F C,union_assoc,pack.covers,
          union_sdiff_of_subset hCE]

/-- Packing with a certified residual size, for arbitrary finite bipartite graphs. -/
theorem packing_with_error (U : Finset α) (V : Finset β) (E : Finset (α × β))
    (hE : E ⊆ U ×ˢ V) :
    ∃ leftover blocks, IsPacking E leftover blocks ∧ Free leftover ∧
      leftover.card^2 ≤ V.card * (leftover.card + (U.card^2-U.card)) := by
  obtain ⟨F,P,pack,hf⟩ := exists_packing E
  refine ⟨F,P,pack,hf,free_edges_squared U V F ?_ hf⟩
  intro e he
  apply hE
  rw [← pack.covers]
  exact mem_union_left _ he

/-- For two sides of size at most n, a packing leaves at most
sqrt(2 n³) edges, expressed as an integer inequality. -/
theorem cell_packing {n : ℕ} (U : Finset α) (V : Finset β) (E : Finset (α × β))
    (hu : U.card ≤ n) (hv : V.card ≤ n) (hE : E ⊆ U ×ˢ V) :
    ∃ leftover blocks, IsPacking E leftover blocks ∧ Free leftover ∧
      leftover.card^2 ≤ 2*n^3 := by
  obtain ⟨F,P,pack,hf,he⟩ := packing_with_error U V E hE
  have hs : F ⊆ E := by rw [← pack.covers]; exact subset_union_left
  have hcard : F.card ≤ n^2 := by
    calc
      _ ≤ (U ×ˢ V).card := card_le_card (hs.trans hE)
      _ = _ := card_product U V
      _ ≤ _ := by simpa only [sq] using Nat.mul_le_mul hu hv
  have hup : U.card^2 - U.card ≤ n^2 :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hu 2)
  refine ⟨F,P,pack,hf,he.trans ?_⟩
  calc
    _ ≤ n * (n^2 + n^2) := Nat.mul_le_mul hv (Nat.add_le_add hcard hup)
    _ = _ := by ring

end SGGridPacking

namespace SGFactorBands

open Finset SGFactorWindow

/-- Uniform reciprocal mass in a dyadic prime band, allowing any subset. -/
theorem reciprocal_band (R : ℕ) (D : Finset ℕ) (hR : 2 ≤ R)
    (hD : ∀ r ∈ D, r.Prime ∧ R ≤ r ∧ r ≤ 2*R) :
    (∑ r ∈ D, (1:ℝ)/r) ≤ 2*Real.log 4 / Real.log R := by
  have hR' : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hlog : 0 < Real.log (R:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hs : D ⊆ Nat.primesLE (2*R) :=
    fun r hr => Nat.mem_primesLE.mpr ⟨(hD r hr).2.2, (hD r hr).1⟩
  have hθ := @Chebyshev.theta_le_log4_mul_x (((2*R:ℕ):ℝ)) (by positivity)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at hθ
  have hsum := (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log p) hs
    (by intro p _ _; exact Real.log_natCast_nonneg p)).trans hθ
  apply (le_div_iff₀ hlog).mpr
  apply (mul_le_mul_iff_right₀ hR').mp
  calc
    (R:ℝ)*((∑ r ∈ D, (1:ℝ)/r) * Real.log R) =
        ∑ r ∈ D, ((R:ℝ)/r)*Real.log R := by
      rw [sum_mul, mul_sum]
      apply sum_congr rfl
      intro r _
      ring
    _ ≤ ∑ r ∈ D, Real.log r := by
      apply sum_le_sum
      intro r hr
      have hRr : (R:ℝ) ≤ r := by exact_mod_cast (hD r hr).2.1
      have hn : (R:ℝ)/r ≤ 1 := (div_le_one (hR'.trans_le hRr)).mpr hRr
      exact (mul_le_of_le_one_left hlog.le hn).trans (Real.log_le_log hR' hRr)
    _ ≤ Real.log 4 * ((2*R:ℕ):ℝ) := hsum
    _ = _ := by push_cast; ring

theorem dyadic_band_upper (X R : ℕ) (D : Finset ℕ) (hX : 65536 ≤ X) (hR : 2 ≤ R)
    (hD : ∀ r ∈ D, r.Prime ∧ Odd r ∧ (4*X+1)^19 ≤ r^200 ∧ r^2 ≤ 4*X+1)
    (band : ∀ r ∈ D, R ≤ r ∧ r ≤ 2*R) :
    ((D.biUnion (rows X (2*X))).card:ℝ) ≤
      590848*Real.log 4*X / ((Real.log X)^2*Real.log R) := by
  have hm := reciprocal_band R D hR (fun r hr => ⟨(hD r hr).1,band r hr⟩)
  apply (reciprocal_budget X D hX hD).trans
  calc
    _ ≤ (295424*(X:ℝ)/(Real.log X)^2) * (2*Real.log 4 / Real.log R) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

/-- When the lower band endpoint passes the rough cutoff, the third
logarithmic saving is uniform in the chosen band. -/
theorem dyadic_band_log_cube (X R : ℕ) (D : Finset ℕ) (hX : 65536 ≤ X) (hR : 2 ≤ R)
    (rough : (4*X+1)^19 ≤ R^200)
    (hD : ∀ r ∈ D, r.Prime ∧ Odd r ∧ R ≤ r ∧ r ≤ 2*R ∧ r^2 ≤ 4*X+1) :
    ((D.biUnion (rows X (2*X))).card:ℝ) ≤
      (118169600/19:ℝ)*Real.log 4*X / (Real.log X)^3 := by
  have hx : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hxp := zero_lt_one.trans hx
  have hr : (1:ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  have hlx := Real.log_pos hx
  have hlr := Real.log_pos hr
  have hpow : (X:ℝ)^19 ≤ (R:ℝ)^200 := by
    exact_mod_cast (Nat.pow_le_pow_left (show X ≤ 4*X+1 by omega) 19).trans rough
  have hlog := Real.log_le_log (pow_pos hxp 19) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  have band := dyadic_band_upper X R D hX hR
    (fun r hrD => ⟨(hD r hrD).1,(hD r hrD).2.1,
      rough.trans (Nat.pow_le_pow_left (hD r hrD).2.2.1 _), (hD r hrD).2.2.2.2⟩)
    (fun r hrD => ⟨(hD r hrD).2.2.1,(hD r hrD).2.2.2.1⟩)
  apply band.trans
  apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos hlx) hlr) (pow_pos hlx 3)).mpr
  have hfac : 0 ≤ Real.log 4*(X:ℝ)*(Real.log X)^2 := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left hlog hfac]

/-- The same bound sums over finitely many selected bands. Each input in
the union is counted once, even when the chosen bands overlap. -/
theorem selected_bands_log_cube (X : ℕ) (bands : Finset ℕ) (D : ℕ → Finset ℕ)
    (hX : 65536 ≤ X) (hR : ∀ R ∈ bands, 2 ≤ R ∧ (4*X+1)^19 ≤ R^200)
    (hD : ∀ R ∈ bands, ∀ r ∈ D R, r.Prime ∧ Odd r ∧ R ≤ r ∧ r ≤ 2*R ∧ r^2 ≤ 4*X+1) :
    ((bands.biUnion (fun R => (D R).biUnion (rows X (2*X)))).card:ℝ) ≤
      bands.card * ((118169600/19:ℝ)*Real.log 4*X / (Real.log X)^3) := by
  calc
    _ ≤ ∑ R ∈ bands, (((D R).biUnion (rows X (2*X))).card:ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _R ∈ bands, ((118169600/19:ℝ)*Real.log 4*X / (Real.log X)^3) :=
      sum_le_sum fun R h => dyadic_band_log_cube X R (D R) hX (hR R h).1 (hR R h).2 (hD R h)
    _ = _ := by simp

end SGFactorBands

namespace SGResidueRuns

open Finset

variable {r : ℕ} [Fact r.Prime]

private theorem correlation_zero_shift (hodd : r ≠ 2) {c : ZMod r} (hc : c ≠ 0) :
    ∑ t : ZMod r, quadraticChar (ZMod r) t * quadraticChar (ZMod r) (t+c) = -1 := by
  let e : ZMod r ≃ ZMod r :=
    { toFun := fun t => 1 + c/t
      invFun := fun s => c/(s-1)
      left_inv := by intro t; simp [div_eq_mul_inv]; field_simp
      right_inv := by intro s; simp [div_eq_mul_inv]; field_simp; ring }
  have hh : ringChar (ZMod r) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hval (t : ZMod r) : quadraticChar (ZMod r) t * quadraticChar (ZMod r) (t+c) =
      quadraticChar (ZMod r) (e t) - (if t=0 then 1 else 0) := by
    change _ = quadraticChar (ZMod r) (1+c/t) - _
    by_cases ht : t=0
    · simp [ht]
    · simp only [ht,if_false,sub_zero]
      have he : t*(t+c) = t^2*(1+c/t) := by field_simp
      rw [← map_mul, he, map_mul, quadraticChar_sq_one' ht,one_mul]
  simp_rw [hval]
  rw [sum_sub_distrib, e.sum_comp,quadraticChar_sum_zero hh]
  simp

/-- The complete two-shift correlation, including the coincident-shift term. -/
theorem correlation (hodd : r ≠ 2) (a b : ZMod r) :
    ∑ t : ZMod r, quadraticChar (ZMod r) (t+a) * quadraticChar (ZMod r) (t+b) =
      (if a=b then (r:ℤ) else 0) - 1 := by
  let f (t : ZMod r) := quadraticChar (ZMod r) t * quadraticChar (ZMod r) (t+(b-a))
  have hsum : (∑ t : ZMod r, quadraticChar (ZMod r) (t+a) * quadraticChar (ZMod r) (t+b)) =
      ∑ t, f t := by
    convert Equiv.sum_comp (Equiv.addRight a) f using 1
    apply sum_congr rfl
    intro t _
    change _ = quadraticChar (ZMod r) (t+a) * quadraticChar (ZMod r) ((t+a)+(b-a))
    rw [show t+a+(b-a) = t+b by ring]
  rw [hsum]
  by_cases hab : a=b
  · subst b
    have hdiag (t : ZMod r) : f t = 1-(if t=0 then (1:ℤ) else 0) := by
      by_cases ht : t=0
      · simp [f,ht]
      · simpa [f,ht,pow_two] using quadraticChar_sq_one ht
    simp_rw [hdiag]
    simp [sum_sub_distrib, ZMod.card]
  · simpa [f,hab] using correlation_zero_shift hodd (sub_ne_zero.mpr (Ne.symm hab))

/-- Starts of k successive nonzero quadratic residues. -/
def starts (r k : ℕ) [Fact r.Prime] : Finset (ZMod r) :=
  univ.filter fun t => ∀ i : Fin k, quadraticChar (ZMod r) (t+i.val) = 1

theorem run_bound (hodd : r ≠ 2) {k : ℕ} (hk : 0 < k) (hkr : k < r) :
    k*(starts r k).card ≤ r-k := by
  classical
  let a : Fin k → ZMod r := fun i => i.val
  let f (t : ZMod r) (i : Fin k) : ℤ := quadraticChar (ZMod r) (t+a i)
  have hi : Function.Injective a := by
    intro i j h
    have hh := congrArg ZMod.val h
    simp [a,ZMod.val_natCast,Nat.mod_eq_of_lt (i.isLt.trans hkr),Nat.mod_eq_of_lt (j.isLt.trans hkr)] at hh
    exact Fin.ext hh
  have hmoment : (∑ t : ZMod r, (∑ i : Fin k, f t i)^2) = (k:ℤ)*(r-k) := by
    calc
      _ = ∑ i : Fin k, ∑ j : Fin k, ∑ t : ZMod r, f t i*f t j := by
        simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro _ _
        rw [sum_comm]
      _ = ∑ i : Fin k, ∑ j : Fin k, ((if i=j then (r:ℤ) else 0)-1) := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        simpa [f,hi.eq_iff] using correlation hodd (a i) (a j)
      _ = _ := by simp [sum_sub_distrib,mul_sub]
  have hsub : ∑ t ∈ starts r k, (∑ i : Fin k, f t i)^2 ≤ ∑ t : ZMod r, (∑ i : Fin k, f t i)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  have hone (t : ZMod r) (ht : t ∈ starts r k) : (∑ i : Fin k, f t i) = k := by
    have h := (mem_filter.mp ht).2
    change (∑ i : Fin k, quadraticChar (ZMod r) (t+i.val)) = k
    simp_rw [h]
    simp
  rw [hmoment] at hsub
  have he : ∑ t ∈ starts r k, (∑ i : Fin k, f t i)^2 = ((starts r k).card:ℤ)*k^2 := by
    calc
      _ = ∑ _t ∈ starts r k, (k:ℤ)^2 := sum_congr rfl (fun t ht => by rw [hone t ht])
      _ = _ := by simp
  rw [he] at hsub
  have hc : (k:ℤ)*((starts r k).card*k) ≤ k*((r:ℤ)-k) := by nlinarith only [hsub]
  have hle := (mul_le_mul_iff_right₀ (show (0:ℤ)<k by exact_mod_cast hk)).mp hc
  rw [← Nat.cast_sub hkr.le] at hle
  exact_mod_cast (show (k:ℤ)*(starts r k).card ≤ (r-k:ℕ) by simpa [mul_comm] using hle)

/-- The exact real quadratic form of the shifted quadratic-character vectors. -/
theorem real_gram (hodd : r ≠ 2) {k : ℕ} (hkr : k ≤ r) (a : Fin k → ℝ) :
    (∑ t : ZMod r, (∑ i : Fin k, a i * (quadraticChar (ZMod r) (t+i.val) : ℝ))^2) =
      r * ∑ i, (a i)^2 - (∑ i, a i)^2 := by
  classical
  let h (i : Fin k) : ZMod r := i.val
  let f (t : ZMod r) (i : Fin k) : ℝ := quadraticChar (ZMod r) (t+h i)
  have inj : Function.Injective h := by
    intro i j he
    have hh := congrArg ZMod.val he
    simp [h,ZMod.val_natCast,Nat.mod_eq_of_lt (i.isLt.trans_le hkr),Nat.mod_eq_of_lt (j.isLt.trans_le hkr)] at hh
    exact Fin.ext hh
  have cor (i j : Fin k) : (∑ t, f t i * f t j) = (if i=j then (r:ℝ) else 0)-1 := by
    have hz := correlation hodd (h i) (h j)
    simp only [inj.eq_iff] at hz
    unfold f
    by_cases hij : i=j <;> simp only [hij,if_true,if_false] at hz ⊢ <;> exact_mod_cast hz
  change (∑ t, (∑ i, a i*f t i)^2) = _
  calc
    _ = ∑ i, ∑ j, ∑ t, (a i*f t i)*(a j*f t j) := by
      simp_rw [sq, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro _ _
      rw [sum_comm]
    _ = ∑ i, ∑ j, a i*a j*((if i=j then (r:ℝ) else 0)-1) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [← cor i j, mul_sum]
      apply sum_congr rfl
      intro t _
      ring
    _ = _ := by
      simp_rw [mul_sub,mul_one,mul_ite,mul_zero,sum_sub_distrib]
      simp [sq,Finset.mul_sum,mul_comm]

end SGResidueRuns

namespace SGResidueFilter

open Finset

def cofactors (x r : ℕ) (S : Finset ℕ) :=
  (Ioc 0 (x/r)).filter (fun s => s%r ∈ S)

/-- Both quotient and residue identify the cofactor, including a partially filled last block. -/
theorem cofactor_blocks (x r : ℕ) (S : Finset ℕ) :
    (cofactors x r S).card ≤ (x/r/r+1)*S.card := by
  have h := @Finset.card_le_card_of_injOn ℕ (ℕ × ℕ) (cofactors x r S)
    ((range (x/r/r+1)) ×ˢ S) (fun s => (s/r,s%r))
  rw [card_product,card_range] at h
  apply h
  · intro s hs
    obtain ⟨hi,hs⟩ := mem_filter.mp hs
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Ioc.mp hi).2)),hs⟩
  · intro s _ t _ he
    have hq := congrArg Prod.fst he
    have hr := congrArg Prod.snd he
    change s/r=t/r at hq
    change s%r=t%r at hr
    rw [← Nat.mod_add_div s r,hr,hq,Nat.mod_add_div]

def products (x : ℕ) (D : Finset ℕ) (S : ℕ → Finset ℕ) :=
  D.biUnion fun r => (cofactors x r (S r)).image (r*·)

/-- Any finite set of allowed cofactor residues of density at most 1/k
at each candidate factor gives a global bound for the actual products. -/
theorem product_bound (x k : ℕ) (D : Finset ℕ) (S : ℕ → Finset ℕ)
    (hD : ∀ r ∈ D, 0 < r ∧ r^2 ≤ x ∧ k*(S r).card ≤ r) :
    (k:ℝ)*(products x D S).card ≤ 2*(x:ℝ)* ∑ r ∈ D, (1:ℝ)/r := by
  have hcount : (products x D S).card ≤ ∑ r ∈ D, (cofactors x r (S r)).card :=
    Finset.card_biUnion_le.trans (sum_le_sum (fun _ _ => Finset.card_image_le))
  have hc : ((products x D S).card:ℝ) ≤ ∑ r ∈ D, ((cofactors x r (S r)).card:ℝ) := by
    exact_mod_cast hcount
  apply (mul_le_mul_of_nonneg_left hc k.cast_nonneg).trans
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro r h
  obtain ⟨hr,hx,hm⟩ := hD r h
  have h1 := Nat.mul_le_mul_left k (cofactor_blocks x r (S r))
  rw [show k*((x/r/r+1)*(S r).card) = (x/r/r+1)*(k*(S r).card) by ring] at h1
  have h2 := Nat.mul_le_mul_right r (h1.trans (Nat.mul_le_mul_left _ hm))
  have h3 := (Nat.mul_le_mul_right r (Nat.div_mul_le_self (x/r) r)).trans (Nat.div_mul_le_self x r)
  have h4 : (k*(cofactors x r (S r)).card)*r ≤ 2*x := by
    nlinarith only [h2,h3,hx]
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [← mul_div_assoc,mul_one,le_div_iff₀ hr']
  exact_mod_cast h4

/-- The screening rule is defined by divisibility and cofactor residues. -/
def Pass (S : ℕ → Finset ℕ) (n : ℕ) : Prop :=
  ∀ r ∈ n.primeFactors, r^2 ≤ n → (n/r)%r ∈ S r

theorem prime_pass {n : ℕ} (hn : n.Prime) (S : ℕ → Finset ℕ) : Pass S n := by
  intro r hr hsq
  have hh := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr) hn).mp
    (Nat.dvd_of_mem_primeFactors hr)
  subst r
  have h := hn.two_le
  nlinarith [Nat.mul_le_mul_left n h]

/-- Every composite passing the tests has a witness in the product count. -/
theorem composite_hit {n x : ℕ} (hlo : 1 < n) (hhi : n ≤ x) (hn : ¬n.Prime)
    {S : ℕ → Finset ℕ} (hp : Pass S n) :
    n ∈ products x ((Ioc 0 x).filter fun r => r.Prime ∧ r^2 ≤ x) S := by
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hd : r ∣ n := Nat.minFac_dvd n
  have hsmall : r^2 ≤ n := Nat.minFac_sq_le_self (by omega) hn
  have hle := Nat.le_of_dvd (by omega : 0<n) hd
  apply mem_biUnion.mpr
  refine ⟨r,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hr.pos,hle.trans hhi⟩,hr,hsmall.trans hhi⟩,?_⟩
  apply mem_image.mpr
  refine ⟨n/r,mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.div_pos hle hr.pos,Nat.div_le_div_right hhi⟩,?_⟩,Nat.mul_div_cancel' hd⟩
  exact hp r (Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩) hsmall

end SGResidueFilter

namespace SGScreenedPairs

open Finset SophieGermain SGResidueFilter

/-- A small prime factor at most `k` is rejected. At larger odd primes the
cofactor and its next `k−1` translates must all have quadratic character +1. -/
noncomputable def allowed (k r : ℕ) : Finset ℕ := by
  classical
  exact if h : r.Prime ∧ r ≠ 2 ∧ k < r then
    letI : Fact r.Prime := ⟨h.1⟩
    (SGResidueRuns.starts r k).image ZMod.val
  else ∅

theorem allowed_card (k r : ℕ) (hk : 0 < k) : k*(allowed k r).card ≤ r := by
  classical
  unfold allowed
  split
  · rename_i h
    letI : Fact r.Prime := ⟨h.1⟩
    exact (Nat.mul_le_mul_left k card_image_le).trans
      ((SGResidueRuns.run_bound h.2.1 hk h.2.2).trans (Nat.sub_le _ _))
  · simp

noncomputable def passing {X : ℕ} (v : Window X) (Q c k : ℕ) : Finset ℕ := by
  classical
  exact (SophieGermain.rows v Q c).filter fun p => Pass (allowed k) (companion p)

/-- The deterministic excess over the genuine count is controlled on every
window at once. The estimate also counts composite companions with three or more factors. -/
theorem excess_bound {X : ℕ} (v : Window X) (Q c k : ℕ) (hk : 0 < k) :
    (counts v Q c).prime ≤ (passing v Q c k).card ∧
    (k:ℝ)*(((passing v Q c k).card:ℝ) - (counts v Q c).prime) ≤
      2*(cap X:ℝ)*(1+Real.log (cap X)) := by
  classical
  let x := cap X
  let D := (Ioc 0 x).filter fun r => r.Prime ∧ r^2 ≤ x
  let U := passing v Q c k
  let G := (SophieGermain.rows v Q c).filter fun p => (companion p).Prime
  have hN : (counts v Q c).prime = G.card := by
    change (∑ p ∈ SophieGermain.rows v Q c, if (factors p).length = 1 then 1 else 0) = _
    simp_rw [singleton_iff_prime]
    rw [← sum_filter]
    simp [G]
  have hGU : G ⊆ U := by
    intro p h
    obtain ⟨hm,hp⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hm,prime_pass hp _⟩
  have hin : (U \ G).card ≤ (products x D (allowed k)).card := by
    apply card_le_card_of_injOn companion
    · intro p hp
      obtain ⟨hu,hg⟩ := mem_sdiff.mp hp
      obtain ⟨hrow,hs⟩ := mem_filter.mp hu
      have hn : ¬(companion p).Prime := fun h => hg (mem_filter.mpr ⟨hrow,h⟩)
      have hi := (mem_Ioc.mp (mem_filter.mp hrow).1)
      have hright := v.right
      have hpPos := (mem_filter.mp hrow).2.1.two_le
      exact composite_hit (by unfold companion; omega) (by dsimp [x,cap,companion]; omega) hn hs
    · intro p _ q _ he
      unfold companion at he
      omega
  have hproducts := product_bound x k D (allowed k) (by
    intro r hr
    obtain ⟨_,hp,hsq⟩ := mem_filter.mp hr
    exact ⟨hp.pos,hsq,allowed_card k r hk⟩)
  have hsubset : D ⊆ Icc 1 x := by
    intro r hr
    obtain ⟨hr0,hrx⟩ := mem_Ioc.mp (mem_filter.mp hr).1
    exact mem_Icc.mpr ⟨hr0,hrx⟩
  have hsum : (∑ r ∈ D, (1:ℝ)/r) ≤ 1+Real.log (x:ℝ) := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (f := fun r:ℕ => (1:ℝ)/r) hsubset (by intros; positivity))
    have hh := harmonic_le_one_add_log x
    rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hh
    simpa using hh
  have hgcard := card_le_card hGU
  change (counts v Q c).prime ≤ U.card ∧ _
  rw [hN]
  refine ⟨hgcard,?_⟩
  rw [card_sdiff_of_subset hGU] at hin
  have hreal : (U.card:ℝ)-G.card ≤ (products x D (allowed k)).card := by
    rw [← Nat.cast_sub hgcard]
    exact_mod_cast hin
  exact ((mul_le_mul_of_nonneg_left hreal k.cast_nonneg).trans hproducts).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity))

/-- One explicit list of consecutive shifts works simultaneously for all subwindows. -/
noncomputable def testLength (X j : ℕ) := ⌈(Real.log (cap X))^(j+4)⌉₊

theorem polylog_excess {X : ℕ} (v : Window X) (Q c j : ℕ) (hX : 1 ≤ X) :
    let F := (passing v Q c (testLength X j)).card
    (counts v Q c).prime ≤ F ∧ (F:ℝ) - (counts v Q c).prime ≤
      4*(cap X:ℝ)/(Real.log (cap X))^(j+3) := by
  let L := Real.log (cap X)
  have hcap : (3:ℝ) ≤ (cap X:ℝ) := by exact_mod_cast (show 3 ≤ cap X by unfold cap; omega)
  have hl : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le (by linarith : 0 < (cap X:ℝ))).mpr
    exact Real.exp_one_lt_d9.le.trans (by linarith)
  have hpos : 0 < L := by linarith
  have hceil : L^(j+4) ≤ (testLength X j : ℝ) := Nat.le_ceil _
  have hk : 0 < testLength X j := by
    have hp := (pow_pos hpos (j+4)).trans_le hceil
    exact_mod_cast hp
  obtain ⟨hN,herr⟩ := excess_bound v Q c (testLength X j) hk
  let E := ((passing v Q c (testLength X j)).card:ℝ)-(counts v Q c).prime
  have he : 0 ≤ E := by dsimp [E]; exact sub_nonneg.mpr (by exact_mod_cast hN)
  have hh : L^(j+4)*E ≤ 2*(cap X:ℝ)*(1+L) := (mul_le_mul_of_nonneg_right hceil he).trans herr
  refine ⟨hN, (le_div_iff₀ (pow_pos hpos (j+3))).mpr ?_⟩
  change E*L^(j+3) ≤ 4*(cap X:ℝ)
  apply le_of_mul_le_mul_right _ hpos
  rw [show j+4 = (j+3)+1 by omega,pow_succ] at hh
  have hh' : 2*(cap X:ℝ)*(1+L) ≤ 4*(cap X:ℝ)*L := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (cap X)) (sub_nonneg.mpr hl)]
  linarith only [show E*L^(j+3)*L ≤ 4*(cap X:ℝ)*L by simpa only [mul_assoc,mul_left_comm,mul_comm] using hh.trans hh']

end SGScreenedPairs

namespace SGDirectProgression

open Finset

/-- The reduced progression for a divisor of `2p+1` on the prime-input side. -/
def residue (Q c d : ℕ) : ℕ :=
  if h : Q.Coprime d then (Nat.chineseRemainder h c ((d-1)/2)).val else 1

theorem progression {Q c d : ℕ} (h : Q.Coprime d) (ho : Odd d) (p : ℕ) :
    (p ≡ c [MOD Q] ∧ d ∣ 2*p+1) ↔ p ≡ residue Q c d [MOD Q*d] := by
  obtain ⟨k,hk⟩ := ho
  have he : (d-1)/2 = k := by omega
  have hd2 : d.Coprime 2 := by rw [Nat.coprime_two_right]; exact ⟨k,hk⟩
  have hodd : (2*k+1) ≡ 0 [MOD d] := by rw [show 2*k+1=d by omega]; exact Nat.modulus_modEq_zero
  have hdvd : d ∣ 2*p+1 ↔ p ≡ k [MOD d] := by
    rw [← Nat.modEq_zero_iff_dvd]
    constructor
    · intro hp
      exact Nat.ModEq.cancel_left_of_coprime hd2 (Nat.ModEq.add_right_cancel' 1 (hp.trans hodd.symm))
    · intro hp
      exact ((hp.mul_left 2).add_right 1).trans hodd
  have hres : residue Q c d = (Nat.chineseRemainder h c k).val := by
    unfold residue
    rw [dif_pos h]
    exact congrArg (fun t => (Nat.chineseRemainder h c t).val) he
  rw [hres,hdvd]
  constructor
  · rintro ⟨hQ,hd⟩
    exact Nat.chineseRemainder_modEq_unique h hQ hd
  · intro hp
    obtain ⟨hQ,hd⟩ := (Nat.modEq_and_modEq_iff_modEq_mul h).mpr hp
    exact ⟨hQ.trans (Nat.chineseRemainder h c k).prop.1,hd.trans (Nat.chineseRemainder h c k).prop.2⟩

theorem reduced {Q c d : ℕ} (h : Q.Coprime d) (ho : Odd d) (hc : c.Coprime Q) :
    (residue Q c d).Coprime (Q*d) := by
  obtain ⟨hq,hd⟩ := (progression h ho (residue Q c d)).mpr Nat.ModEq.rfl
  apply Nat.coprime_mul_iff_right.mpr
  refine ⟨hq.gcd_eq.trans hc,?_⟩
  apply Nat.coprime_of_dvd
  intro l hl hla hld
  have h1 := hld.trans hd
  have h2 : l ∣ 2*residue Q c d := dvd_mul_of_dvd_right hla 2
  exact hl.not_dvd_one ((Nat.dvd_add_iff_right h2).mpr h1)

noncomputable def theta (x q a : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 x, if n.Prime ∧ n ≡ a [MOD q] then Real.log n else 0

noncomputable def directMass (A B Q c d : ℕ) : ℝ :=
  ∑ p ∈ Ioc A B, if p.Prime ∧ p ≡ c [MOD Q] ∧ d ∣ 2*p+1 then Real.log p else 0

/-- The two endpoints use exactly the prime logarithmic weights in the distribution theorem. -/
theorem window_theta {Q c d : ℕ} (A B : ℕ) (hAB : A ≤ B) (h : Q.Coprime d) (ho : Odd d) :
    directMass A B Q c d = theta B (Q*d) (residue Q c d) - theta A (Q*d) (residue Q c d) := by
  let f := fun p:ℕ => if p.Prime ∧ p ≡ residue Q c d [MOD Q*d] then Real.log p else 0
  have hs : Icc 1 A ⊆ Icc 1 B := fun p hp => mem_Icc.mpr ⟨(mem_Icc.mp hp).1,(mem_Icc.mp hp).2.trans hAB⟩
  have he : Icc 1 B \ Icc 1 A = Ioc A B := by ext p; simp only [mem_sdiff,mem_Icc,mem_Ioc]; omega
  have hsum := Finset.sum_sdiff hs (f := f)
  rw [he] at hsum
  unfold directMass theta
  simp_rw [progression h ho]
  exact eq_sub_of_add_eq hsum

end SGDirectProgression

namespace SGProductBoundary

open Finset

/-- A product changed by moving a cutoff can affect residue 1 only at divisors of `n-1`. -/
theorem one_row (D : Finset ℕ) (k n : ℕ) (hn : 1 < n) :
    (∑ d ∈ D, (d.divisors.card:ℝ)^k * (if d ∣ n-1 then (1:ℝ) else 0)) ≤
      (((n-1).divisors.card:ℝ))^(k+1) := by
  classical
  let ds := D.filter fun d => d ∣ n-1
  have hs : ds ⊆ (n-1).divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,by omega⟩
  calc
    _ = ∑ d ∈ ds, (d.divisors.card:ℝ)^k := by simp [ds,sum_filter]
    _ ≤ ∑ d ∈ (n-1).divisors, (d.divisors.card:ℝ)^k :=
      sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ ≤ ∑ _d ∈ (n-1).divisors, (((n-1).divisors.card:ℝ))^k := by
      apply sum_le_sum
      intro d hd
      have hh := card_le_card (Nat.divisors_subset_of_dvd (by omega : n-1 ≠ 0) (Nat.dvd_of_mem_divisors hd))
      exact_mod_cast Nat.pow_le_pow_left hh k
    _ = _ := by simp [pow_succ,mul_comm]

/-- Stability of the divisor-weighted progression error under changes of the product pool.
For a changed row, the actual residue term is at most the indicator of `d ∣ n−1` and
the coprime main term is at most `1/φ(d)`. A row may be inserted or deleted. -/
theorem total_error (D bad : Finset ℕ) (k : ℕ) (f : ℕ → ℕ → ℝ)
    (hs : ∀ n ∈ bad, 1 < n)
    (hf : ∀ d ∈ D, ∀ n ∈ bad, |f d n| ≤
      (if d ∣ n-1 then (1:ℝ) else 0) + 1/d.totient) :
    (∑ d ∈ D, (d.divisors.card:ℝ)^k * |∑ n ∈ bad, f d n|) ≤
      (∑ n ∈ bad, (((n-1).divisors.card:ℝ))^(k+1)) +
      (bad.card:ℝ) * ∑ d ∈ D, (d.divisors.card:ℝ)^k /d.totient := by
  classical
  let w := fun d:ℕ => (d.divisors.card:ℝ)^k
  let hit := fun d n:ℕ => if d ∣ n-1 then (1:ℝ) else 0
  calc
    _ ≤ ∑ d ∈ D, ∑ n ∈ bad, w d*(hit d n + 1/d.totient) := by
      apply sum_le_sum
      intro d hd
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun n hn => hf d hd n hn))
    _ = (∑ n ∈ bad, ∑ d ∈ D, w d*hit d n) + (bad.card:ℝ)*∑ d ∈ D, w d/d.totient := by
      simp_rw [mul_add,mul_one_div,sum_add_distrib]
      rw [sum_comm]
      congr 1
      simp [mul_sum]
    _ ≤ _ := add_le_add_left (sum_le_sum fun n hn => one_row D k n (hs n hn)) _

end SGProductBoundary

namespace SGMobiusMass

open Finset SophieGermain

noncomputable section

/-- Semiprime contribution of one eligible row, before summing over the chosen window. -/
def semiWeight (X p : ℕ) : ℝ :=
  ((if (factors p).length = 2 then 1 else 0) +
    (if (factors p).length = 2 ∧ marks X p = 0 then 1 else 0)) / 2

def rowWeight (X p : ℕ) : ℝ :=
  (if (factors p).length = 1 then 1 else 0) + semiWeight X p

theorem rowWeight_range (X p : ℕ) : 0 ≤ rowWeight X p ∧ rowWeight X p ≤ 1 := by
  unfold rowWeight semiWeight
  split_ifs <;> norm_num <;> omega

private theorem sum_prime {X : ℕ} (v : Window X) (Q c : ℕ) :
    (∑ p ∈ rows v Q c, if (factors p).length = 1 then (1:ℝ) else 0) = (counts v Q c).prime := by
  change _ = ((∑ p ∈ rows v Q c, if (factors p).length = 1 then (1:ℕ) else 0 : ℕ) : ℝ)
  push_cast
  rfl

theorem sum_semi {X : ℕ} (v : Window X) (Q c : ℕ) :
    ∑ p ∈ rows v Q c, semiWeight X p = (counts v Q c).Ew := by
  change _ = (((∑ p ∈ rows v Q c, if (factors p).length = 2 then (1:ℕ) else 0 : ℕ) : ℝ) +
    ((∑ p ∈ rows v Q c, if (factors p).length = 2 ∧ marks X p = 0 then (1:ℕ) else 0 : ℕ) : ℝ)) / 2
  push_cast
  simp only [semiWeight, ← Finset.sum_div, sum_add_distrib]

theorem total {X : ℕ} (v : Window X) (Q c : ℕ) :
    ∑ p ∈ rows v Q c, rowWeight X p = (counts v Q c).W := by
  simp only [rowWeight, sum_add_distrib, sum_prime, sum_semi, Counts.W]

private theorem mu_of_row {X p : ℕ} {v : Window X} {Q c : ℕ} (hp : p ∈ rows v Q c) :
    ArithmeticFunction.moebius (companion p) = (-1:ℤ) ^ (factors p).length := by
  obtain ⟨_,_,_,hn,_⟩ := mem_filter.mp hp
  have hs := (Nat.squarefree_iff_nodup_primeFactorsList (by simp [companion] : companion p ≠ 0)).mpr hn
  exact ArithmeticFunction.moebius_apply_of_squarefree hs

/-- Signed Möbius mass after translating every companion by the same nonnegative shift. -/
def signed {X : ℕ} (v : Window X) (Q c h : ℕ) : ℝ :=
  ∑ p ∈ rows v Q c, rowWeight X p * (ArithmeticFunction.moebius (companion p + h) : ℝ)

theorem signed_zero {X : ℕ} (v : Window X) (Q c : ℕ) :
    signed v Q c 0 = (counts v Q c).Ew - (counts v Q c).prime := by
  calc
    _ = ∑ p ∈ rows v Q c, (semiWeight X p - (if (factors p).length = 1 then (1:ℝ) else 0)) := by
      unfold signed
      apply sum_congr rfl
      intro p hp
      rw [Nat.add_zero, mu_of_row hp]
      unfold rowWeight semiWeight
      by_cases h1 : (factors p).length = 1
      · norm_num [h1]
      · by_cases h2 : (factors p).length = 2
        · simp [h2]
        · simp [h1,h2]
    _ = _ := by rw [sum_sub_distrib, sum_semi, sum_prime]

theorem signed_zero_surplus {X : ℕ} (v : Window X) (Q c : ℕ) :
    signed v Q c 0 = (counts v Q c).W - 2*(counts v Q c).prime := by
  rw [signed_zero, Counts.W]
  ring

theorem signed_lt_total_iff {X : ℕ} (v : Window X) (Q c : ℕ) :
    signed v Q c 0 < (counts v Q c).W ↔
      ∃ p ∈ Ioc v.lo v.hi, p.Prime ∧ p % Q = c ∧ (companion p).Prime := by
  rw [← SophieGermain.surplus_iff v Q c, signed_zero, Counts.W]
  constructor <;> intro h <;> linarith

/-- The mass with negative Möbius value at zero shift is exactly the genuine prime count. -/
theorem negative_mass_zero {X : ℕ} (v : Window X) (Q c : ℕ) :
    (∑ p ∈ rows v Q c, if ArithmeticFunction.moebius (companion p) = -1
      then rowWeight X p else 0) = (counts v Q c).prime := by
  rw [← sum_prime]
  apply sum_congr rfl
  intro p hp
  rw [mu_of_row hp]
  unfold rowWeight semiWeight
  by_cases h1 : (factors p).length = 1
  · norm_num [h1]
  · by_cases h2 : (factors p).length = 2
    · norm_num [h2]
    · simp [h1,h2]

end

end SGMobiusMass

namespace SGCoFactorVariance

open Finset
noncomputable section

/-- A real Legendre sign with a natural-number modulus. All moduli in the estimate are prime. -/
def sign (r s i : ℕ) : ℝ :=
  if hr : r.Prime then
    letI : Fact r.Prime := ⟨hr⟩
    ((quadraticChar (ZMod r) ((s:ZMod r)+i) : ℤ) : ℝ)
  else 0

private theorem one_modulus (x r K : ℕ) (hr : r.Prime) (ho : r ≠ 2) (hK : K ≤ r)
    (hsq : r^2 ≤ x) (S : Finset ℕ) (hS : S ⊆ Ioc 0 (x/r))
    (w : ℕ → ℝ) (hw : ∀ s ∈ S, w s ≤ 1) (a : Fin K → ℝ) :
    ∑ s ∈ S, w s * (∑ i, a i * sign r s i.val)^2 ≤
      (2*(x:ℝ)/r) * ∑ i, (a i)^2 := by
  classical
  letI : Fact r.Prime := ⟨hr⟩
  let f (t : ZMod r) : ℝ := (∑ i : Fin K, a i * (quadraticChar (ZMod r) (t+i.val):ℝ))^2
  have hf (t : ZMod r) : 0 ≤ f t := sq_nonneg _
  have hnorm : (∑ t, f t) ≤ r * ∑ i, (a i)^2 := by
    change (∑ t, (∑ i : Fin K, a i * (quadraticChar (ZMod r) (t+i.val):ℝ))^2) ≤ _
    rw [SGResidueRuns.real_gram ho hK]
    linarith [sq_nonneg (∑ i, a i)]
  let F (t : ZMod r) := S.filter fun s : ℕ => (s : ZMod r) = t
  have hcnt (t : ZMod r) : (F t).card ≤ x/r/r+1 := by
    have hsub : F t ⊆ SGResidueFilter.cofactors x r {t.val} := by
      intro s hs
      obtain ⟨hm,he⟩ := mem_filter.mp hs
      apply mem_filter.mpr
      refine ⟨hS hm,mem_singleton.mpr ?_⟩
      simpa only [ZMod.val_natCast] using congrArg ZMod.val he
    exact (card_le_card hsub).trans (by simpa using SGResidueFilter.cofactor_blocks x r {t.val})
  have hag : ∑ s ∈ S, f (s:ZMod r) = ∑ t : ZMod r, ((F t).card:ℝ)*f t := by
    calc
      _ = ∑ s ∈ S, ∑ t : ZMod r, if (s:ZMod r)=t then f t else 0 := by simp
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro t _
        rw [← Finset.sum_filter]
        simp [F]
  have hmul : (x/r/r+1)*r*r ≤ 2*x := by
    have hd := (Nat.mul_le_mul_right r (Nat.div_mul_le_self (x/r) r)).trans (Nat.div_mul_le_self x r)
    nlinarith only [hd,hsq]
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have hfrac : ((x/r/r+1:ℕ):ℝ)*r ≤ 2*(x:ℝ)/r :=
    (le_div_iff₀ hr').mpr (by exact_mod_cast hmul)
  calc
    _ ≤ ∑ s ∈ S, f (s:ZMod r) := by
      apply sum_le_sum
      intro s hs
      simpa only [f,sign,dif_pos hr] using mul_le_of_le_one_left (hf (s:ZMod r)) (hw s hs)
    _ ≤ ((x/r/r+1:ℕ):ℝ)*∑ t, f t := by
      rw [hag,mul_sum]
      exact sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt t) (hf t))
    _ ≤ ((x/r/r+1:ℕ):ℝ)*(r*∑ i, (a i)^2) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hfrac (sum_nonneg (fun _ _ => sq_nonneg _))

/-- Total weight in a set of distinct cofactor rows for each selected prime. -/
def mass (D : Finset ℕ) (S : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ r ∈ D, ∑ s ∈ S r, w r s

/-- Weighted signed count at the indicated shift. -/
def signedCount (D : Finset ℕ) (S : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ r ∈ D, ∑ s ∈ S r, w r s * sign r s i

/-- The total squared imbalance among the first K shifts for any family of actual cofactor
sets, with arbitrary weights in [0,1]. -/
theorem short_shift_variance (x K : ℕ) (D : Finset ℕ) (S : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hD : ∀ r ∈ D, r.Prime ∧ r≠2 ∧ K≤r ∧ r^2≤x ∧ S r ⊆ Ioc 0 (x/r))
    (hw : ∀ r ∈ D, ∀ s ∈ S r, 0 ≤ w r s ∧ w r s ≤ 1) :
    (∑ i : Fin K, (signedCount D S w i.val)^2) ≤
      2*mass D S w*x * ∑ r ∈ D, (1:ℝ)/r := by
  classical
  let a (i : Fin K) := signedCount D S w i.val
  let A := ∑ i, (a i)^2
  let f (r s : ℕ) := ∑ i : Fin K, a i * sign r s i.val
  let E (r : ℕ) := ∑ s ∈ S r, w r s
  let V (r : ℕ) := ∑ s ∈ S r, w r s * (f r s)^2
  let T (r : ℕ) := ∑ s ∈ S r, w r s * f r s
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hE (r : ℕ) (hr : r ∈ D) : 0 ≤ E r := sum_nonneg fun s hs => (hw r hr s hs).1
  have hV (r : ℕ) (hr : r ∈ D) : 0 ≤ V r := sum_nonneg fun s hs => mul_nonneg (hw r hr s hs).1 (sq_nonneg _)
  have hsum : (∑ r ∈ D, T r) = A := by
    simp only [T,f,mul_sum]
    calc
      _ = ∑ r ∈ D, ∑ i : Fin K, ∑ s ∈ S r, w r s*(a i*sign r s i.val) :=
        sum_congr rfl fun r _ => sum_comm
      _ = ∑ i : Fin K, ∑ r ∈ D, ∑ s ∈ S r, w r s*(a i*sign r s i.val) := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rw [sq]
        conv_rhs => enter [2]; change ∑ r ∈ D, ∑ s ∈ S r, w r s * sign r s i.val
        simp only [mul_sum]
        apply sum_congr rfl
        intro r _
        apply sum_congr rfl
        intro s _
        ring
  have hcs (r : ℕ) (hr : r∈D) : (T r)^2 ≤ E r * V r :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (S r)
      (fun s hs => (hw r hr s hs).1)
      (fun s hs => mul_nonneg (hw r hr s hs).1 (sq_nonneg (f r s)))
      (fun s _ => (show (w r s*f r s)^2 = w r s*(w r s*(f r s)^2) by ring).le)
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul D hE hV hcs
  rw [hsum] at hc
  have htot : (∑ r ∈ D, V r) ≤ (2*(x:ℝ)*∑ r ∈ D, (1:ℝ)/r)*A := by
    calc
      _ ≤ ∑ r ∈ D, (2*(x:ℝ)/r)*A := by
        apply sum_le_sum
        intro r hr
        obtain ⟨hp,ho,hk,hsq,hs⟩ := hD r hr
        exact one_modulus x r K hp ho hk hsq (S r) hs (w r) (fun s h => (hw r hr s h).2) a
      _ = _ := by simp only [mul_sum,sum_mul,div_eq_mul_inv,one_mul]
  have hm := hc.trans (mul_le_mul_of_nonneg_left htot (sum_nonneg hE))
  change A ≤ _
  by_cases ha : A=0
  · rw [ha]
    have hmass : 0 ≤ mass D S w := sum_nonneg hE
    positivity
  · have hapos := lt_of_le_of_ne hA (Ne.symm ha)
    apply (le_of_mul_le_mul_right ?_ hapos)
    change _ ≤ 2*(∑ r ∈ D, E r)*x*(∑ r ∈ D, (1:ℝ)/r)*A
    nlinarith only [hm]

end
end SGCoFactorVariance

namespace SGActualVariance

open Finset SophieGermain SGFactorSupport SGCoFactorVariance SGMobiusMass

/-- Group the original semiprime inputs by their smaller prime factor. -/
def fiber {X : ℕ} (v : Window X) (Q c r : ℕ) : Finset ℕ :=
  (semiprimeRows v Q c).filter (fun p => smallerFactor p = r)

def cofactors {X : ℕ} (v : Window X) (Q c r : ℕ) : Finset ℕ :=
  (fiber v Q c r).image (fun p => companion p / r)

noncomputable def weight (X r s : ℕ) : ℝ := semiWeight X (r*s/2)

private theorem fiber_data {X r p : ℕ} {v : Window X} {Q c : ℕ} (hp : p ∈ fiber v Q c r) :
    r * (companion p / r) = companion p ∧ 0 < companion p / r ∧ companion p / r ≤ cap X / r := by
  obtain ⟨hs,hf⟩ := mem_filter.mp hp
  have h := factor_data v Q c hs
  rw [hf] at h
  obtain ⟨_,_,_,_,ha⟩ := h
  obtain ⟨hb,_,hd,hpr⟩ := mem_filter.mp ha
  have hc : companion p ≤ cap X := by have := (mem_Ioc.mp hb).2; unfold companion cap; omega
  exact ⟨Nat.mul_div_cancel' hd, hpr.pos, Nat.div_le_div_right hc⟩

private theorem recover {X r p : ℕ} {v : Window X} {Q c : ℕ} (hp : p ∈ fiber v Q c r) :
    r*(companion p/r)/2 = p := by rw [(fiber_data hp).1]; unfold companion; omega

private theorem sum_by_factors {X : ℕ} (v : Window X) (Q c : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ r ∈ active v Q c, ∑ s ∈ cofactors v Q c r, f (r*s/2) r s =
      ∑ p ∈ semiprimeRows v Q c, f p (smallerFactor p) (companion p / smallerFactor p) := by
  calc
    _ = ∑ r ∈ active v Q c, ∑ p ∈ fiber v Q c r, f p (smallerFactor p) (companion p/smallerFactor p) := by
      apply sum_congr rfl
      intro r _
      unfold cofactors
      rw [sum_image]
      · apply sum_congr rfl
        intro p hp
        rw [recover hp, (mem_filter.mp hp).2]
      · intro p hp u hu he
        change companion p/r = companion u/r at he
        calc
          p = r*(companion p/r)/2 := (recover hp).symm
          _ = r*(companion u/r)/2 := by rw [he]
          _ = u := recover hu
    _ = _ := sum_fiberwise_of_maps_to (fun _ hp => mem_image_of_mem smallerFactor hp) _

theorem actual_mass {X : ℕ} (v : Window X) (Q c : ℕ) :
    mass (active v Q c) (cofactors v Q c) (weight X) = (counts v Q c).Ew := by
  calc
    _ = ∑ p ∈ semiprimeRows v Q c, semiWeight X p := sum_by_factors v Q c (fun p _ _ => semiWeight X p)
    _ = ∑ p ∈ SophieGermain.rows v Q c, semiWeight X p := by
      rw [semiprimeRows, sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases h : (factors p).length = 2 <;> simp [h,semiWeight]
    _ = _ := sum_semi v Q c

/-- Total squared imbalance of the first `K` translated Legendre signs on the actual weighted
semiprime companions in the given window and residue class. -/
theorem actual_variance {X : ℕ} (v : Window X) (Q c K : ℕ) (hK : K^200 ≤ (cap X)^19) :
    (∑ i : Fin K, (∑ p ∈ semiprimeRows v Q c, semiWeight X p *
      sign (smallerFactor p) (companion p / smallerFactor p) i.val)^2) ≤
      2 * (counts v Q c).Ew * cap X * ∑ r ∈ active v Q c, (1:ℝ)/r := by
  have hd (r : ℕ) (hr : r ∈ active v Q c) :
      r.Prime ∧ r ≠ 2 ∧ K ≤ r ∧ r^2 ≤ cap X ∧ cofactors v Q c r ⊆ Ioc 0 (cap X/r) := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    obtain ⟨hprime,hodd,hlo,hsq,_⟩ := factor_data v Q c hp
    refine ⟨hprime,by obtain ⟨k,hk⟩ := hodd; omega,?_,hsq,?_⟩
    · by_contra! h
      exact (hK.trans hlo).not_gt (Nat.pow_lt_pow_left h (by decide))
    · intro s hs
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
      exact mem_Ioc.mpr (fiber_data hu).2
  have hw (r : ℕ) (_ : r ∈ active v Q c) (s : ℕ) (hs : s ∈ cofactors v Q c r) :
      0 ≤ weight X r s ∧ weight X r s ≤ 1 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    rw [weight,recover hp]
    have hlen := (mem_filter.mp (mem_filter.mp hp).1).2
    simpa [rowWeight,hlen] using rowWeight_range X p
  have hsv := short_shift_variance (cap X) K (active v Q c) (cofactors v Q c) (weight X) hd hw
  have he (i : Fin K) : signedCount (active v Q c) (cofactors v Q c) (weight X) i.val =
      ∑ p ∈ semiprimeRows v Q c, semiWeight X p * sign (smallerFactor p) (companion p/smallerFactor p) i.val :=
    sum_by_factors v Q c (fun p r s => semiWeight X p * sign r s i.val)
  simpa only [actual_mass,he] using hsv

end SGActualVariance

namespace SGAffineSieve

open Finset SGTwoSieve SophieGermain

/-- Interval counts for any prescribed subset of the residue classes. -/
theorem classes (A B d : ℕ) [NeZero d] (hAB : A ≤ B) (z : Finset (ZMod d)) :
    |(((Ioc A B).filter (fun u : ℕ => (u:ZMod d) ∈ z)).card : ℝ) -
      (z.card:ℝ)*((B-A:ℕ):ℝ)/d| ≤ z.card := by
  classical
  let C := fun v:ZMod d => (((Ioc A B).filter (fun n => n ≡ v.val [MOD d])).card:ℝ)
  let L : ℝ := ((B-A:ℕ):ℝ)/d
  have he (n:ℕ) (v:ZMod d) : n ≡ v.val [MOD d] ↔ (n:ZMod d)=v := by
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  have hs : (((Ioc A B).filter (fun u : ℕ => (u:ZMod d)∈z)).card:ℝ) = ∑ v ∈ z, C v := by
    calc
      _ = ∑ n ∈ Ioc A B, (if (n:ZMod d)∈z then (1:ℝ) else 0) := by rw [← sum_filter]; simp
      _ = ∑ n ∈ Ioc A B, ∑ v ∈ z, if (n:ZMod d)=v then (1:ℝ) else 0 := by simp
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro v _
        simp only [C,← he]
        rw [← sum_filter]; simp
  have hm : (z.card:ℝ)*((B-A:ℕ):ℝ)/d = ∑ _v ∈ z, L := by simp [L,mul_div_assoc]
  rw [hs,hm,← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _v ∈ z, (1:ℝ) := sum_le_sum fun v _ => SGFactorRoots.one_class A B v.val d hAB (NeZero.pos d)
    _ = _ := by simp

theorem affine_discrepancy (A B m b d : ℕ) (hAB : A ≤ B) (hm : m.Coprime d)
    (hsf : Squarefree d) (ho : ¬2 ∣ d) :
    |(((Ioc A B).filter (fun u => d ∣ pairProduct (m*u+b))).card:ℝ) -
      (2:ℝ)^d.primeFactors.card *((B-A:ℕ):ℝ)/d| ≤ 2^d.primeFactors.card := by
  classical
  letI : NeZero d := ⟨hsf.ne_zero⟩
  let e : ZMod d ≃ ZMod d := (ZMod.unitOfCoprime m hm).mulLeft.trans (Equiv.addRight (b:ZMod d))
  let z : Finset (ZMod d) := univ.filter fun t => SGTwoRoots.Root (e t)
  have hz : z.card = 2^d.primeFactors.card := by
    rw [← SGTwoRoots.rho_squarefree hsf ho]
    have h := Nat.card_congr (e.subtypeEquiv (p := fun t => SGTwoRoots.Root (e t)) (q := SGTwoRoots.Root) (fun _ => Iff.rfl))
    simpa [z,SGTwoRoots.rho,Nat.card_eq_fintype_card,Fintype.card_subtype] using h
  have he (n:ℕ) : e (n:ZMod d) = ((m*n+b:ℕ):ZMod d) := by
    change (↑(ZMod.unitOfCoprime m hm):ZMod d)*n+b = _
    simp [ZMod.coe_unitOfCoprime]
  have hh (n:ℕ) : (n:ZMod d)∈z ↔ d ∣ pairProduct (m*n+b) := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [z,SGTwoRoots.Root,pairProduct,he]
  simpa only [hh,hz,Nat.cast_pow,Nat.cast_ofNat] using classes A B d hAB z

/-- The same two-dimensional sieve applies in every progression whose step is coprime
to the sieve primes. In particular this accepts prime-square steps and any intercept. -/
theorem survivor_bound (A B m b R : ℕ) (hAB : A ≤ B) (hm : 0 < m) (hR : 1 ≤ R)
    (hunit : (sieveProduct 2 R).Coprime m) :
    (((Ioc A B).filter (fun u => (sieveProduct 2 R).Coprime (pairProduct (m*u+b)))).card : ℝ) ≤
      ((B-A:ℕ):ℝ) / denominator (sieveProduct 2 R) R + (R:ℝ)^8 := by
  let P := sieveProduct 2 R
  let F := fun u:ℕ => m*u+b
  have hi : Function.Injective F := fun _ _ h => Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h)
  have hsf : Squarefree P := sieveProduct_squarefree 2 R
  have hodd : ¬2 ∣ P := fun h => (mem_filter.mp ((prime_dvd_sieveProduct 2 R Nat.prime_two).mp h)).2.2.1 rfl
  have h := survivor_upper ((Ioc A B).image F) P R hsf hodd hR (by
    intro d hd
    have dvd := Nat.dvd_of_mem_divisors hd
    have sf := hsf.squarefree_of_dvd dvd
    have odd : ¬2 ∣ d := fun h => hodd (h.trans dvd)
    have hcard : (2:ℝ)^d.primeFactors.card ≤ d := by
      exact_mod_cast ((SGTwoRoots.rho_squarefree sf odd) ▸ SGTwoRoots.rho_le d (Nat.pos_of_mem_divisors hd))
    rw [filter_image,card_image_of_injective _ hi,card_image_of_injective _ hi,Nat.card_Ioc]
    simp only [F,div_mul_eq_mul_div]
    exact (affine_discrepancy A B m b d hAB ((hunit.coprime_dvd_left dvd).symm) sf odd).trans hcard)
  rw [filter_image,card_image_of_injective _ hi,card_image_of_injective _ hi,Nat.card_Ioc] at h
  exact h

/-- Uniform upper bound for actual rough prime inputs along an affine progression. The step
may have arbitrary powers of primes at or above the rough cutoff, and may include a power of two. -/
theorem rough_window_upper {X : ℕ} (v : Window X) (Q c A Y m b : ℕ) (hY : 2 ≤ Y)
    (hYX : Y ≤ X) (hm : 0 < m)
    (hstep : ∀ l : ℕ, l.Prime → l ∣ m → l ≠ 2 → (4*Y+1)^19 ≤ l^200) :
    (((Ioc A (A+Y)).filter (fun u => m*u+b ∈ rows v Q c)).card : ℝ) ≤
      9232*(Y:ℝ)/(Real.log (Y:ℝ))^2 := by
  obtain ⟨T,hT,hTY,hcut,hcalc⟩ := SGDyadicCutoff.exists_integer_cutoff hY (le_refl Y)
  let R := T^2
  have hR : 1 ≤ R := Nat.one_le_pow _ _ hT
  have hpunit : (sieveProduct 2 R).Coprime m := by
    apply Nat.coprime_of_dvd
    intro l hl hp hm'
    have hr := mem_filter.mp ((prime_dvd_sieveProduct 2 R hl).mp hp)
    have hle : l ≤ R := Nat.lt_succ_iff.mp (mem_range.mp hr.1)
    exact hcut.not_ge ((hstep l hl hm' hr.2.2.1).trans (Nat.pow_le_pow_left hle 200))
  have hsub : ((Ioc A (A+Y)).filter (fun u => m*u+b ∈ rows v Q c)) ⊆
      ((Ioc A (A+Y)).filter (fun u => (sieveProduct 2 R).Coprime (pairProduct (m*u+b)))) := by
    intro u hu
    obtain ⟨hi,hp⟩ := mem_filter.mp hu
    have hcut' : R^200 < (cap X)^19 := hcut.trans_le (Nat.pow_le_pow_left (show 4*Y+1 ≤ cap X by unfold cap; omega) 19)
    exact mem_filter.mpr ⟨hi,(mem_filter.mp (SGTwoSurvives.rows_subset v Q c (hTY.trans hYX) hcut' hp)).2⟩
  have hs := survivor_bound A (A+Y) m b R (by omega) hm hR hpunit
  rw [Nat.add_sub_cancel_left] at hs
  have hlog : 0 < Real.log ((T:ℝ)+1) := Real.log_pos (by exact_mod_cast (show 1 < T+1 by omega))
  have hden := interval_denominator_log_square T
  let G := denominator (sieveProduct 2 R) R
  change _ ≤ 9*G at hden
  have hG : 0<G := by nlinarith only [hden,sq_pos_of_pos hlog]
  have hm' : (Y:ℝ)/G ≤ 9*(Y:ℝ)/(Real.log ((T:ℝ)+1))^2 := by
    apply (div_le_div_iff₀ hG (sq_pos_of_pos hlog)).mpr
    linarith only [mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg (α:=ℝ) Y)]
  exact (show (_:ℝ) ≤ _ by exact_mod_cast card_le_card hsub).trans
    (hs.trans ((add_le_add_left hm' _).trans hcalc))

end SGAffineSieve

namespace SGMarkedSieve

open Finset MathlibNt.SieveTheory.LiuWeight SGTwoSieve SGSwitchWeightEnvelope

attribute [local irreducible] envelopeConstant

/-- Summing the divisor error per root class costs at most the number of moduli
times an envelope for eight to the number of distinct prime factors. -/
theorem divisor_error {P R : ℕ} (sf : Squarefree P) (hR : 1 ≤ R) (C : ℝ) (hC : 0 ≤ C)
    (w err : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1) (hs : ∀ n, w n ≠ 0 → n ≤ R)
    (herr : ∀ d ∈ P.divisors, |err d| ≤ C*2^d.primeFactors.card) :
    ∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared w d| * |err d| ≤
      C*envelopeConstant*((R^2:ℕ):ℝ)^(1+1/16:ℝ) := by
  let D := R^2
  let U := C*(envelopeConstant*(D:ℝ)^(1/16:ℝ))
  have hU : 0 ≤ U := mul_nonneg hC (mul_nonneg envelopeConstant_pos.le (Real.rpow_nonneg (by positivity) _))
  let K := P.divisors.filter (· ≤ D)
  have hcard : K.card ≤ D := by
    have hsub : K ⊆ Icc 1 D := by
      intro d hd
      obtain ⟨hm,hle⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm,hle⟩
    simpa using card_le_card hsub
  have hDP : 0 < (D:ℝ) := by dsimp [D]; positivity
  calc
    _ ≤ ∑ d ∈ K, U := by
      rw [show (∑ d ∈ K, U) = ∑ d ∈ P.divisors, if d ≤ D then U else 0 from Finset.sum_filter ..]
      apply sum_le_sum
      intro d hd
      have hl := SGOptimized.lambdaSquared_envelope w (R := R) (d := d) hw hs
      by_cases h : d ≤ D
      · rw [if_pos h]
        rw [if_pos h] at hl
        have hsf := sf.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
        have ht := mul_le_mul hl (herr d hd) (abs_nonneg _) (sq_nonneg _)
        rw [squarefree_tau d hsf,Nat.cast_pow,Nat.cast_ofNat] at ht
        calc
          _ ≤ _ := ht
          _ = C*(8:ℝ)^d.primeFactors.card := by
            rw [show (8:ℝ) = (2:ℝ)^3 by norm_num,pow_right_comm (2:ℝ) 3 d.primeFactors.card]
            ring
          _ ≤ U := mul_le_mul_of_nonneg_left (omega_upper d D hsf h) hC
      · rw [if_neg h]
        rw [if_neg h] at hl
        exact mul_nonpos_of_nonpos_of_nonneg hl (abs_nonneg _)
    _ = (K.card:ℝ)*U := by simp
    _ ≤ (D:ℝ)*U := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hU
    _ = _ := by
      change _ = C*envelopeConstant*(D:ℝ)^(1+1/16:ℝ)
      rw [Real.rpow_add hDP,Real.rpow_one]
      dsimp only [U]
      ring

/-- Two-form survivor bound with a discrepancy proportional to the actual number of
classes at each squarefree modulus. Any marking of the inputs may be used. -/
theorem survivor (inputs : Finset ℕ) (P R : ℕ) (sf : Squarefree P)
    (odd : ¬2 ∣ P) (hR : 1 ≤ R) (C : ℝ) (hC : 0 ≤ C)
    (discrepancy : ∀ d ∈ P.divisors,
      |(((inputs.filter fun m => d ∣ pairProduct m).card : ℝ)) -
        (2:ℝ)^d.primeFactors.card / d * inputs.card| ≤ C*2^d.primeFactors.card) :
    ((inputs.filter fun m => P.Coprime (pairProduct m)).card : ℝ) ≤
      inputs.card / denominator P R + C*envelopeConstant*((R^2:ℕ):ℝ)^(1+1/16:ℝ) := by
  let S := model inputs P sf odd
  obtain ⟨w,_,hw,hs,_,hbound⟩ := SGOptimized.finite_upper S hR
  have hcop : S.siftedSum = ((inputs.filter fun m => P.Coprime (pairProduct m)).card : ℝ) := by
    change (∑ n ∈ inputs.image pairProduct, if P.Coprime n then (1:ℝ) else 0) = _
    rw [Finset.sum_image pairProduct_injective.injOn, ← Finset.sum_filter]
    simp
  have herr : ∀ d ∈ P.divisors, |S.rem d| ≤ C*2^d.primeFactors.card := by
    intro d hd
    change |(∑ n ∈ inputs.image pairProduct, if d ∣ n then (1:ℝ) else 0) -
      (2:ℝ)^d.primeFactors.card / d * inputs.card| ≤ _
    rw [Finset.sum_image pairProduct_injective.injOn, ← Finset.sum_filter]
    simpa using discrepancy d hd
  have hb := divisor_error sf hR C hC w S.rem hw (fun n h => (hs n h).2) herr
  change S.errSum (BoundingSieve.lambdaSquared w) ≤ _ at hb
  rw [model_denominator] at hbound
  rw [← hcop]
  exact hbound.trans (add_le_add_right hb _)

end SGMarkedSieve

namespace SGSignWords

open Finset SophieGermain SGResidueFilter

/-- A sign word specifies a nonzero quadratic-character value at each shift. -/
def signValue (b : Bool) : ℤ := if b then 1 else -1

private theorem signValue_injective : Function.Injective signValue := by
  intro b c h
  cases b <;> cases c <;> simp_all [signValue]

/-- Allowed cofactor residues for a common translate and a prescribed sign word. -/
noncomputable def allowed {k : ℕ} (t : ℕ) (w : Fin k → Bool) (r : ℕ) : Finset ℕ := by
  classical
  exact if h : r.Prime ∧ r ≠ 2 ∧ k < r then
    letI : Fact r.Prime := ⟨h.1⟩
    (univ.filter (fun z : ZMod r =>
      ∀ i : Fin k, quadraticChar (ZMod r) (z + t + i.val) = signValue (w i))).image ZMod.val
  else ∅

theorem allowed_all_plus (k r : ℕ) :
    allowed 0 (fun _ : Fin k => true) r = SGScreenedPairs.allowed k r := by
  classical
  unfold allowed SGScreenedPairs.allowed
  split
  · simp [SGResidueRuns.starts, signValue]
  · rfl

private theorem word_unique {k r t s : ℕ} {u v : Fin k → Bool}
    (hu : s ∈ allowed t u r) (hv : s ∈ allowed t v r) : u = v := by
  classical
  unfold allowed at hu hv
  split at hu
  · rename_i h
    simp only [dif_pos h] at hv
    letI : Fact r.Prime := ⟨h.1⟩
    obtain ⟨z, hz, hs⟩ := mem_image.mp hu
    obtain ⟨y, hy, hs'⟩ := mem_image.mp hv
    have hzy := ZMod.val_injective r (hs.trans hs'.symm)
    subst y
    funext i
    apply signValue_injective
    exact ((mem_filter.mp hz).2 i).symm.trans ((mem_filter.mp hy).2 i)
  · simp at hu

/-- At a composite, one small prime divisor already determines any passing word. -/
theorem pass_two_iff_prime {k t n : ℕ} (hn : 1 < n) {u v : Fin k → Bool} (hne : u ≠ v) :
    Pass (allowed t u) n ∧ Pass (allowed t v) n ↔ n.Prime := by
  constructor
  · rintro ⟨hu, hv⟩
    by_contra hc
    let r := n.minFac
    have hr : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩
    have hs : r^2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
    exact hne (word_unique (hu r hr hs) (hv r hr hs))
  · exact fun hp => ⟨prime_pass hp _, prime_pass hp _⟩

noncomputable def passing {X k : ℕ} (v : Window X) (Q c t : ℕ) (w : Fin k → Bool) : Finset ℕ := by
  classical
  exact (rows v Q c).filter fun p => Pass (allowed t w) (companion p)

def genuine {X : ℕ} (v : Window X) (Q c : ℕ) : Finset ℕ :=
  (rows v Q c).filter fun p => (companion p).Prime

theorem passing_all_plus {X : ℕ} (v : Window X) (Q c k : ℕ) :
    passing v Q c 0 (fun _ : Fin k => true) = SGScreenedPairs.passing v Q c k := by
  unfold passing SGScreenedPairs.passing
  rw [show allowed 0 (fun _ : Fin k => true) = SGScreenedPairs.allowed k from
    funext (allowed_all_plus k)]

theorem genuine_card {X : ℕ} (v : Window X) (Q c : ℕ) :
    (genuine v Q c).card = (counts v Q c).prime := by
  change _ = ∑ p ∈ rows v Q c, if (factors p).length = 1 then 1 else 0
  simp_rw [singleton_iff_prime]
  rw [← sum_filter]
  simp [genuine]

/-- Intersecting any two different words leaves exactly the genuine prime companions. -/
theorem inter_eq_genuine {X k : ℕ} (v : Window X) (Q c t : ℕ)
    {u w : Fin k → Bool} (hne : u ≠ w) :
    passing v Q c t u ∩ passing v Q c t w = genuine v Q c := by
  classical
  ext p
  simp only [passing, genuine, mem_inter, mem_filter]
  constructor
  · rintro ⟨⟨hr,hu⟩,_,hw⟩
    have hp := (mem_filter.mp hr).2.1.two_le
    have hn : 1 < companion p := by unfold companion; omega
    exact ⟨hr,(pass_two_iff_prime hn hne).mp ⟨hu,hw⟩⟩
  · rintro ⟨hr,hp⟩
    exact ⟨⟨hr, prime_pass hp _⟩, hr, prime_pass hp _⟩

theorem inter_card {X k : ℕ} (v : Window X) (Q c t : ℕ)
    {u w : Fin k → Bool} (hne : u ≠ w) :
    (passing v Q c t u ∩ passing v Q c t w).card = (counts v Q c).prime := by
  rw [inter_eq_genuine v Q c t hne, genuine_card]

/-- Composite survivors can be charged to at most one sign word. -/
theorem sum_excess_le {X k : ℕ} (v : Window X) (Q c t : ℕ) (S : Finset (Fin k → Bool)) :
    ∑ w ∈ S, ((passing v Q c t w).card - (counts v Q c).prime) ≤
      (rows v Q c).card - (counts v Q c).prime := by
  classical
  let G := genuine v Q c
  let U := passing v Q c t (k:=k)
  have hGU (w) : G ⊆ U w := by
    intro p hp
    obtain ⟨hr,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hr, prime_pass hp _⟩
  have hGR : G ⊆ rows v Q c := filter_subset _ _
  have hd : (S : Set (Fin k → Bool)).PairwiseDisjoint (fun w => U w \ G) := by
    intro u _ w _ hne
    apply Finset.disjoint_left.mpr
    intro p hu hw
    apply (mem_sdiff.mp hu).2
    rw [show G = U u ∩ U w from (inter_eq_genuine v Q c t hne).symm]
    exact mem_inter.mpr ⟨(mem_sdiff.mp hu).1,(mem_sdiff.mp hw).1⟩
  have hsub : S.biUnion (fun w => U w \ G) ⊆ rows v Q c \ G := by
    intro p hp
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp hp
    exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw).1).1,(mem_sdiff.mp hw).2⟩
  have h := card_le_card hsub
  rw [card_biUnion hd, card_sdiff_of_subset hGR] at h
  simp_rw [card_sdiff_of_subset (hGU _)] at h
  simpa only [G,U,genuine_card] using h

/-- A product of two distinct primes has exactly one passing word when every tested
cofactor value is nonzero at its smaller prime. -/
theorem semiprime_unique_word {r s k t : ℕ} [hr : Fact r.Prime] (hs : s.Prime)
    (hrs : r < s) (hodd : r ≠ 2) (hkr : k < r)
    (hnz : ∀ i : Fin k, (s : ZMod r) + t + i.val ≠ 0) :
    ∃! w : Fin k → Bool, Pass (allowed t w) (r*s) := by
  classical
  let w (i : Fin k) := decide (quadraticChar (ZMod r) ((s : ZMod r) + t + i.val) = 1)
  have hgood : r.Prime ∧ r ≠ 2 ∧ k < r := ⟨hr.out,hodd,hkr⟩
  have hw : s%r ∈ allowed t w r := by
    unfold allowed
    rw [dif_pos hgood]
    apply mem_image.mpr
    refine ⟨(s : ZMod r), mem_filter.mpr ⟨mem_univ _,?_⟩, ZMod.val_natCast _ _⟩
    intro i
    by_cases h : quadraticChar (ZMod r) ((s : ZMod r) + t + i.val) = 1
    · have hwi : w i = true := decide_eq_true h
      rw [hwi]
      exact h
    · have hwi : w i = false := decide_eq_false h
      rw [hwi]
      exact (quadraticChar_eq_neg_one_iff_not_one (hnz i)).mpr h
  have hsmall : r^2 ≤ r*s := by simpa [sq] using Nat.mul_le_mul_left r hrs.le
  have hrmem : r ∈ (r*s).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr.out, dvd_mul_right _ _, Nat.mul_ne_zero hr.out.ne_zero hs.ne_zero⟩
  refine ⟨w,?_,?_⟩
  · intro l hl hls
    have hp := Nat.prime_of_mem_primeFactors hl
    rcases hp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hl) with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hp hr.out).mp h
      subst l
      simpa [Nat.mul_div_cancel_left s hr.out.pos] using hw
    · have he := (Nat.prime_dvd_prime_iff_eq hp hs).mp h
      subst l
      exact False.elim ((not_le_of_gt (Nat.mul_lt_mul_of_pos_right hrs hs.pos)) (by simpa [sq] using hls))
  · intro z hz
    apply word_unique (hz r hrmem hsmall)
    simpa [Nat.mul_div_cancel_left s hr.out.pos] using hw

/-- At least one of the sign words charges at most an average share of the composites. -/
theorem exists_sparse_word {X k : ℕ} (v : Window X) (Q c t : ℕ) :
    ∃ w : Fin k → Bool, 2^k * ((passing v Q c t w).card - (counts v Q c).prime) ≤
      (rows v Q c).card - (counts v Q c).prime := by
  classical
  let S : Finset (Fin k → Bool) := univ
  let e (w : Fin k → Bool) := (passing v Q c t w).card - (counts v Q c).prime
  let M := (rows v Q c).card - (counts v Q c).prime
  have h : ∑ w ∈ S, e w ≤ M := sum_excess_le v Q c t S
  have h' : ∑ w ∈ S, S.card * e w ≤ ∑ _w ∈ S, M := by
    simpa only [← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id] using Nat.mul_le_mul_left S.card h
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le (show S.Nonempty from univ_nonempty) h'
  exact ⟨w, by simpa [S,e,M,Fintype.card_fun] using hw⟩

/-- Two bounds on individual screens force a genuine pair if their sum exceeds the
cardinality of their union. All three counts are taken on the same window. -/
theorem two_screen_surplus {X k : ℕ} (v : Window X) (Q c t : ℕ)
    {u w : Fin k → Bool} (hne : u ≠ w) :
    (passing v Q c t u ∪ passing v Q c t w).card <
      (passing v Q c t u).card + (passing v Q c t w).card ↔ 0 < (counts v Q c).prime := by
  have h := card_union_add_card_inter (passing v Q c t u) (passing v Q c t w)
  rw [inter_card v Q c t hne] at h
  omega

/-- Appending a sign also increases the minimum admissible prime divisor. -/
theorem allowed_child_subset {k r t : ℕ} (w : Fin k → Bool) (b : Bool) :
    allowed t (Fin.snoc w b) r ⊆ allowed t w r := by
  classical
  intro s hs
  unfold allowed at hs ⊢
  split at hs
  · rename_i h
    letI : Fact r.Prime := ⟨h.1⟩
    have hp : r.Prime ∧ r ≠ 2 ∧ k < r := ⟨h.1,h.2.1,by omega⟩
    rw [dif_pos hp]
    obtain ⟨z,hz,hval⟩ := mem_image.mp hs
    refine mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,?_⟩,hval⟩
    intro i
    simpa using (mem_filter.mp hz).2 i.castSucc
  · simp at hs

theorem pass_child_parent {k t n : ℕ} (w : Fin k → Bool) (b : Bool)
    (h : Pass (allowed t (Fin.snoc w b)) n) : Pass (allowed t w) n :=
  fun r hr hs => allowed_child_subset w b (h r hr hs)

theorem child_subset {X k : ℕ} (v : Window X) (Q c t : ℕ)
    (w : Fin k → Bool) (b : Bool) :
    passing v Q c t (Fin.snoc w b) ⊆ passing v Q c t w := by
  classical
  intro p hp
  obtain ⟨hrow,hpass⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hrow,pass_child_parent w b hpass⟩

/-- The two child counts together with the parents that drop out give the parent
count plus exactly one extra count for each genuine pair. -/
theorem child_balance {X k : ℕ} (v : Window X) (Q c t : ℕ) (w : Fin k → Bool) :
    let P := passing v Q c t w
    let A := passing v Q c t (Fin.snoc w false)
    let B := passing v Q c t (Fin.snoc w true)
    A.card + B.card + (P \ (A ∪ B)).card = P.card + (counts v Q c).prime := by
  classical
  dsimp only
  let P := passing v Q c t w
  let A := passing v Q c t (Fin.snoc w false)
  let B := passing v Q c t (Fin.snoc w true)
  change A.card + B.card + (P \ (A ∪ B)).card = P.card + _
  have hsub : A ∪ B ⊆ P := union_subset (child_subset v Q c t w false) (child_subset v Q c t w true)
  have hi : (A ∩ B).card = (counts v Q c).prime := by
    apply inter_card
    intro he
    have hh := congrFun he (Fin.last k)
    simp at hh
  have h := card_union_add_card_inter A B
  have hle := card_le_card hsub
  rw [card_sdiff_of_subset hsub]
  omega

/-- For a squarefree semiprime, a surviving prefix extends exactly once when
the longer word fits the least prime and all its tested cofactor residues are nonzero. -/
theorem semiprime_child_unique {r s k t : ℕ} [hr : Fact r.Prime] (hs : s.Prime)
    (hrs : r < s) (hodd : r ≠ 2) (hfit : k+1 < r) (w : Fin k → Bool)
    (hp : Pass (allowed t w) (r*s))
    (hnz : ∀ i : Fin (k+1), (s : ZMod r) + t + i.val ≠ 0) :
    ∃! b : Bool, Pass (allowed t (Fin.snoc w b)) (r*s) := by
  obtain ⟨u,hu,huniq⟩ := semiprime_unique_word hs hrs hodd hfit hnz
  have he := Fin.snoc_init_self u
  have hparent := pass_child_parent (Fin.init u) (u (Fin.last k)) (he.symm ▸ hu)
  have hi : Fin.init u = w := by
    by_contra h
    have hlarge : 1 < r*s := by nlinarith [hr.out.two_le, hs.two_le]
    have hprime := (pass_two_iff_prime hlarge h).mp ⟨hparent,hp⟩
    exact (Nat.not_prime_mul hr.out.ne_one hs.ne_one) hprime
  refine ⟨u (Fin.last k),?_,?_⟩
  · change Pass (allowed t (Fin.snoc w (u (Fin.last k)))) (r*s)
    rwa [← hi, he]
  · intro b hb
    have hwords := huniq (Fin.snoc w b) hb
    simpa using congrFun hwords (Fin.last k)

private theorem mem_allowed_cofactor {r s k t : ℕ} [hr : Fact r.Prime] (hodd : r ≠ 2)
    (hfit : k < r) (w : Fin k → Bool) :
    s % r ∈ allowed t w r ↔
      ∀ i : Fin k, quadraticChar (ZMod r) ((s : ZMod r) + t + i.val) = signValue (w i) := by
  classical
  unfold allowed
  rw [dif_pos (show r.Prime ∧ r ≠ 2 ∧ k < r from ⟨hr.out,hodd,hfit⟩)]
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := mem_image.mp h
    have he' : z = (s : ZMod r) := ZMod.val_injective r (he.trans (ZMod.val_natCast r s).symm)
    subst z
    exact (mem_filter.mp hz).2
  · intro h
    exact mem_image.mpr ⟨(s : ZMod r),mem_filter.mpr ⟨mem_univ _,h⟩,ZMod.val_natCast r s⟩

/-- A semiprime parent loses its extension precisely at the size cutoff or a zero
of the new cofactor character. Prior tested values are controlled by the parent. -/
theorem semiprime_child_iff {r s k t : ℕ} [hr : Fact r.Prime] (hs : s.Prime)
    (hrs : r < s) (hodd : r ≠ 2) (w : Fin k → Bool) (hp : Pass (allowed t w) (r*s)) :
    (∃! b : Bool, Pass (allowed t (Fin.snoc w b)) (r*s)) ↔
      k+1 < r ∧ (s : ZMod r) + t + k ≠ 0 := by
  classical
  have hsmall : r^2 ≤ r*s := by simpa [sq] using Nat.mul_le_mul_left r hrs.le
  have hrmem : r ∈ (r*s).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hr.out, dvd_mul_right _ _, Nat.mul_ne_zero hr.out.ne_zero hs.ne_zero⟩
  have loc {j : ℕ} {u : Fin j → Bool} (hz : Pass (allowed t u) (r*s)) :
      s % r ∈ allowed t u r := by
    simpa [Nat.mul_div_cancel_left s hr.out.pos] using hz r hrmem hsmall
  have nz {z : ZMod r} {b : Bool} (he : quadraticChar (ZMod r) z = signValue b) : z ≠ 0 := by
    rintro rfl
    cases b <;> simp [signValue] at he
  constructor
  · rintro ⟨b,hb,_⟩
    have hc := loc hb
    have hfit : k+1 < r := by
      by_contra hn
      simp [allowed,hn] at hc
    refine ⟨hfit,?_⟩
    have hel := (mem_allowed_cofactor hodd hfit (Fin.snoc w b)).mp hc (Fin.last k)
    simpa using nz hel
  · rintro ⟨hfit,hnext⟩
    apply semiprime_child_unique hs hrs hodd hfit w hp
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hnext
    · have hj := (mem_allowed_cofactor hodd (by omega) w).mp (loc hp) j
      exact nz hj

end SGSignWords

namespace SophieGermain

open Finset

/-- The rough prime inputs before enforcing that the companion is squarefree. -/
def rawRoughRows {X : ℕ} (v : Window X) (Q c : ℕ) : Finset ℕ :=
  (Ioc v.lo v.hi).filter (fun p =>
    p.Prime ∧ p % Q = c ∧ ∀ r ∈ factors p, (cap X)^19 ≤ r^200)

set_option maxHeartbeats 750000 in
/-- At the original roughness cutoff, the loss from deleting repeated prime
factors is at most x/m for every positive integer m strictly below the cutoff. -/
theorem squarefree_cleanup {X m : ℕ} (v : Window X) (Q c : ℕ)
    (hm : 0 < m) (hcut : m^200 < (cap X)^19) :
    ((rawRoughRows v Q c).card : ℝ) ≤ (counts v Q c).rough + (cap X : ℝ)/m := by
  classical
  let x := cap X
  let raw := rawRoughRows v Q c
  let kept := rows v Q c
  let mults (r : ℕ) := (range (x+1)).filter (fun n => n ≠ 0 ∧ r^2 ∣ n)
  have hsub : kept ⊆ raw := by
    intro p hp
    obtain ⟨hI,hp,hc,_,hf⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hI,hp,hc,hf⟩
  have cover : (raw \ kept).card ≤ ((Ioc m x).biUnion mults).card := by
    apply card_le_card_of_injOn companion
    · intro p hp
      obtain ⟨hr,hk⟩ := mem_sdiff.mp hp
      obtain ⟨hI,hp',hc,hf⟩ := mem_filter.mp hr
      have hpos : 0 < companion p := by simp [companion]
      have hbound : companion p ≤ x := by
        have hh := (mem_Ioc.mp hI).2.trans v.right
        dsimp [companion,x,cap]
        omega
      have hsf : ¬ Squarefree (companion p) := fun h =>
        hk (mem_filter.mpr ⟨hI,hp',hc,h.nodup_primeFactorsList,hf⟩)
      rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      obtain ⟨r,rprime,rsq⟩ := hsf
      have rd : r ∣ companion p := (dvd_mul_right r r).trans rsq
      have rf : r ∈ factors p := (Nat.mem_primeFactorsList hpos.ne').mpr ⟨rprime,rd⟩
      have rgt : m < r := by
        by_contra! hn
        exact (not_le_of_gt hcut) ((hf r rf).trans (Nat.pow_le_pow_left hn 200))
      apply mem_biUnion.mpr
      exact ⟨r,mem_Ioc.mpr ⟨rgt,(Nat.le_of_dvd hpos rd).trans hbound⟩,
        mem_filter.mpr ⟨mem_range.mpr (by omega),hpos.ne',by simpa [sq] using rsq⟩⟩
    · intro p _ q _ h
      dsimp [companion] at h
      omega
  have hcnt : (raw \ kept).card ≤ ∑ r ∈ Ioc m x, x / r^2 := by
    simpa only [mults,Nat.card_multiples'] using cover.trans card_biUnion_le
  have hx : m ≤ x := by
    by_contra! hn
    have h1 : x^19 ≤ m^19 := Nat.pow_le_pow_left hn.le _
    have h2 : m^19 ≤ m^200 := Nat.pow_le_pow_right hm (by decide)
    exact (not_le_of_gt hcut) (h1.trans h2)
  have sum_bound : (∑ r ∈ Ioc m x, ((x / r^2 : ℕ) : ℝ)) ≤ (x : ℝ) / m := by
    calc
      _ ≤ ∑ r ∈ Ioc m x, (x : ℝ) * ((r : ℝ)^2)⁻¹ := by
        apply sum_le_sum
        intro r _
        calc
          ((x / r^2 : ℕ) : ℝ) ≤ (x : ℝ) / ((r^2 : ℕ) : ℝ) := Nat.cast_div_le
          _ = _ := by rw [Nat.cast_pow,div_eq_mul_inv]
      _ = (x : ℝ) * ∑ r ∈ Ioc m x, ((r : ℝ)^2)⁻¹ := (mul_sum ..).symm
      _ ≤ (x : ℝ) * ((m : ℝ)⁻¹ - (x : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub hm.ne' hx) (Nat.cast_nonneg x)
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg x))) (Nat.cast_nonneg x)
  have hdis : ((raw \ kept).card : ℝ) ≤ (x : ℝ) / m :=
    le_trans (by exact_mod_cast hcnt) sum_bound
  have hcard := card_sdiff_add_card_eq_card hsub
  change (raw.card : ℝ) ≤ (kept.card : ℝ) + (x : ℝ) / m
  have hc : ((raw \ kept).card : ℝ) + (kept.card : ℝ) = raw.card := by exact_mod_cast hcard
  linarith only [hc,hdis]

set_option maxHeartbeats 750000 in
/-- At the specified cutoff, squarefree cleanup costs at most two times
x^(181/200), uniformly in the class and the subwindow. -/
theorem squarefree_cleanup_power {X : ℕ} (v : Window X) (Q c : ℕ)
    (hlarge : 2 ≤ (cap X : ℝ)^(19/200 : ℝ)) :
    ((rawRoughRows v Q c).card : ℝ) ≤
      (counts v Q c).rough + 2 * (cap X : ℝ)^(181/200 : ℝ) := by
  let x : ℝ := cap X
  let z := x^(19/200 : ℝ)
  let m := ⌈z⌉₊ - 1
  have hx : 0 < x := by
    change (0 : ℝ) < ((4*X+1 : ℕ) : ℝ)
    positivity
  have hz : 2 ≤ z := hlarge
  have hz' : 0 < z := by linarith
  have hc := Nat.le_ceil z
  have hp : 1 ≤ ⌈z⌉₊ := Nat.ceil_pos.mpr hz'
  have hm_eq : (m : ℝ) + 1 = (⌈z⌉₊ : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel hp)
  have hm : 0 < m := by exact_mod_cast (show 0 < (m : ℝ) by linarith)
  have hlt : (m : ℝ) < z := by linarith only [hm_eq,Nat.ceil_lt_add_one hz'.le]
  have hcut : m^200 < (cap X)^19 := by
    have hu := pow_lt_pow_left₀ hlt (Nat.cast_nonneg m) (by decide : 200 ≠ 0)
    have hpow : z^200 = x^19 := by
      dsimp only [z]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    rw [hpow] at hu
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_pow,Nat.cast_pow]
    exact hu
  have he : x / (m : ℝ) ≤ 2 * x ^ (181/200 : ℝ) := by
    have hm' : z ≤ 2 * (m : ℝ) := by linarith
    have hpow : x ^ (181/200 : ℝ) * z = x := by
      dsimp only [z]
      rw [← Real.rpow_add hx]
      norm_num
    rw [div_le_iff₀ (by exact_mod_cast hm)]
    calc
      x = x ^ (181/200 : ℝ) * z := hpow.symm
      _ ≤ x ^ (181/200 : ℝ) * (2 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hm' (Real.rpow_nonneg hx.le _)
      _ = _ := by ring
  exact (squarefree_cleanup v Q c hm hcut).trans (add_le_add_right he _)

end SophieGermain

namespace SGSignWords

open Finset SGResidueFilter

/-- If the symbols four and one places before the next test differ, that next
cofactor value is nonzero. A zero would give previous values -4 and -1,
whose quotient is a nonzero square. A semiprime parent therefore extends once. -/
theorem semiprime_child_of_opposite_signs {r s k t : ℕ} [hr : Fact r.Prime]
    (hs : s.Prime) (hrs : r < s) (hk : 4 ≤ k) (hfit : k+1 < r)
    (w : Fin k → Bool)
    (hop : w ⟨k-4, by omega⟩ ≠ w ⟨k-1, by omega⟩)
    (hp : Pass (allowed t w) (r*s)) :
    ∃! b : Bool, Pass (allowed t (Fin.snoc w b)) (r*s) := by
  classical
  have hodd : r ≠ 2 := by omega
  apply (semiprime_child_iff hs hrs hodd w hp).2
  refine ⟨hfit, ?_⟩
  intro hz
  have hrmem : r ∈ (r*s).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hr.out, dvd_mul_right _ _, Nat.mul_ne_zero hr.out.ne_zero hs.ne_zero⟩
  have hsmall : r^2 ≤ r*s := by simpa [sq] using Nat.mul_le_mul_left r hrs.le
  have hl : s%r ∈ allowed t w r := by
    simpa [Nat.mul_div_cancel_left s hr.out.pos] using hp r hrmem hsmall
  unfold allowed at hl
  rw [dif_pos (show r.Prime ∧ r ≠ 2 ∧ k < r from ⟨hr.out,hodd,by omega⟩)] at hl
  obtain ⟨z,hzmem,hval⟩ := mem_image.mp hl
  have heq := ZMod.val_injective r (hval.trans (ZMod.val_natCast r s).symm)
  subst z
  let i : Fin k := ⟨k-4, by omega⟩
  let j : Fin k := ⟨k-1, by omega⟩
  have hi : (i.val : ZMod r) + 4 = k := by
    simpa using congrArg (fun n : ℕ => (n : ZMod r))
      (show i.val + 4 = k by dsimp [i]; omega)
  have hj : (j.val : ZMod r) + 1 = k := by
    simpa using congrArg (fun n : ℕ => (n : ZMod r))
      (show j.val + 1 = k by dsimp [j]; omega)
  have h4 : (s : ZMod r) + t + i.val = -4 := by linear_combination hz + hi
  have h1 : (s : ZMod r) + t + j.val = -1 := by linear_combination hz + hj
  have htwo : (2 : ZMod r) ≠ 0 := by
    change ¬ ((2 : ℕ) : ZMod r) = 0
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hc : quadraticChar (ZMod r) (-4) = quadraticChar (ZMod r) (-1) := by
    rw [show (-4 : ZMod r) = (2 : ZMod r)^2 * (-1) by ring, map_mul,
      quadraticChar_sq_one' htwo, one_mul]
  have hwi := (mem_filter.mp hzmem).2 i
  have hwj := (mem_filter.mp hzmem).2 j
  rw [h4] at hwi
  rw [h1] at hwj
  have hsign := hwi.symm.trans (hc.trans hwj)
  apply hop
  change w i = w j
  cases ha : w i <;> cases hb : w j <;> simp_all [signValue]

end SGSignWords

namespace SGCoFactorVariance

open Finset

/-- The sum of cofactor signs in a consecutive block of H offsets. -/
noncomputable def block (r s H : ℕ) : ℝ := ∑ i ∈ range H, sign r s i

private theorem full_block {r : ℕ} [hr : Fact r.Prime] (ho : r ≠ 2) (s : ℕ) :
    block r s r = 0 := by
  classical
  have h := SGResidueRuns.real_gram (r := r) ho (le_refl r) (fun _ => (1 : ℝ))
  simp only [one_mul,one_pow,sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at h
  have hz : (∑ t : ZMod r, (∑ i : Fin r, (quadraticChar (ZMod r) (t+i.val) : ℝ))^2) = 0 := by
    rw [h]; ring
  have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg _)).mp hz
    (s : ZMod r) (mem_univ _)
  rw [block, ← Fin.sum_univ_eq_sum_range]
  simp only [sign,dif_pos hr.out]
  nlinarith only [hsq]

theorem block_remainder {r : ℕ} (hr : r.Prime) (ho : r ≠ 2) (s H : ℕ) :
    block r s H = block r s (H % r) := by
  letI : Fact r.Prime := ⟨hr⟩
  induction H using Nat.strong_induction_on with
  | h H ih =>
    by_cases hl : H < r
    · rw [Nat.mod_eq_of_lt hl]
    · have hpos := hr.pos
      have hh : H-r < H := Nat.sub_lt (by omega) hpos
      have he : H-r+r=H := Nat.sub_add_cancel (by omega)
      have hs : block r s H = block r s (H-r) := by
        unfold block
        conv_lhs => rw [← he, sum_range_add]
        have hper : (∑ i ∈ range r, sign r s (H-r+i)) = block r (s+(H-r)) r := by
          unfold block
          apply sum_congr rfl
          intro i _
          simp [sign,hr,Nat.cast_add,add_assoc]
        rw [hper,full_block ho,add_zero]
      rw [hs,ih _ hh]
      exact congrArg (block r s) (Nat.mod_eq_sub_mod (by omega : r ≤ H)).symm

end SGCoFactorVariance

namespace SGActualVariance

open Finset SophieGermain SGFactorSupport SGCoFactorVariance SGMobiusMass

/-- Product of the translated cofactor signs at all prime factors up to the
square root. The empty product is one. -/
noncomputable def smallSignProduct (p i : ℕ) : ℝ :=
  (((factors p).filter (fun r => r^2 ≤ companion p)).map
    (fun r => sign r (companion p/r) i)).prod

private theorem prime_product {p : ℕ} (h : (factors p).length = 1) (i : ℕ) :
    smallSignProduct p i = 1 := by
  have hp := singleton_iff_prime.mp h
  have hf : factors p = [companion p] := Nat.primeFactorsList_prime hp
  have hgt : companion p < (companion p)^2 := by
    have hpr := hp.two_le
    nlinarith
  simp [smallSignProduct,hf,not_le.mpr hgt]

private theorem semi_product {p : ℕ} (hn : (factors p).Nodup)
    (h : (factors p).length = 2) (i : ℕ) :
    smallSignProduct p i = sign (smallerFactor p) (companion p / smallerFactor p) i := by
  obtain ⟨r,s,hs⟩ := List.length_eq_two.mp h
  have hsort := (Nat.primeFactorsList_sorted (companion p)).pairwise
  change (factors p).Pairwise (· ≤ ·) at hsort
  have hle : r ≤ s := by simpa [hs] using hsort
  have hne : r ≠ s := by simpa [hs] using hn
  have hlt := lt_of_le_of_ne hle hne
  have hsp : s.Prime := Nat.prime_of_mem_primeFactorsList (show s ∈ factors p by simp [hs])
  have he := Nat.prod_primeFactorsList (n := companion p) (by simp [companion])
  change (factors p).prod = companion p at he
  have hq : r*s = companion p := by simpa [hs] using he
  have hr : r^2 ≤ companion p := by rw [← hq,sq]; exact Nat.mul_le_mul_left r hle
  have hS : ¬s^2 ≤ companion p := by
    rw [← hq,sq]
    exact not_le_of_gt (Nat.mul_lt_mul_of_pos_right hlt hsp.pos)
  simp [smallSignProduct,smallerFactor,hs,hr,hS]

/-- Squared translation sums on the weighted prime-or-semiprime rows,
with an empty set of small prime factors contributing one at every offset. -/
noncomputable def blockEnergy {X : ℕ} (v : Window X) (Q c H : ℕ) : ℝ :=
  ∑ p ∈ rows v Q c, rowWeight X p * (∑ i ∈ range H, smallSignProduct p i)^2

theorem blockEnergy_bounds {X : ℕ} (v : Window X) (Q c H : ℕ) :
    (counts v Q c).prime * (H:ℝ)^2 ≤ blockEnergy v Q c H ∧
    blockEnergy v Q c H ≤ (counts v Q c).prime * (H:ℝ)^2 +
      2 * (cap X : ℝ) * (active v Q c).card := by
  classical
  let b (p : ℕ) := block (smallerFactor p) (companion p/smallerFactor p) H
  have hsplit : blockEnergy v Q c H =
      (counts v Q c).prime * (H:ℝ)^2 + ∑ p ∈ semiprimeRows v Q c, semiWeight X p * (b p)^2 := by
    unfold blockEnergy
    change _ = ((∑ p ∈ rows v Q c, if (factors p).length=1 then (1:ℕ) else 0 : ℕ):ℝ)*_ + _
    rw [Nat.cast_sum, sum_mul, semiprimeRows, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have hn := (mem_filter.mp hp).2.2.2.1
    by_cases h1 : (factors p).length=1
    · simp [rowWeight,semiWeight,h1,prime_product h1]
    · by_cases h2 : (factors p).length=2
      · simp [rowWeight,h2,semi_product hn h2,b,block]
      · simp [rowWeight,semiWeight,h1,h2]
  rw [hsplit]
  have hw (r s : ℕ) (h : s ∈ cofactors v Q c r) : 0 ≤ weight X r s ∧ weight X r s ≤ 1 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    rw [weight,recover hp]
    have hlen := (mem_filter.mp (mem_filter.mp hp).1).2
    simpa [rowWeight,hlen] using rowWeight_range X p
  have hgroup := sum_by_factors v Q c (fun p r s => semiWeight X p * (block r s H)^2)
  change (∑ r ∈ active v Q c, ∑ s ∈ cofactors v Q c r, weight X r s * (block r s H)^2) =
    ∑ p ∈ semiprimeRows v Q c, semiWeight X p * (b p)^2 at hgroup
  rw [← hgroup]
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg (fun r _ =>
      sum_nonneg (fun s hs => mul_nonneg (hw r s hs).1 (sq_nonneg _))))
  · apply add_le_add_right
    calc
      _ ≤ ∑ _r ∈ active v Q c, 2 * (cap X : ℝ) := by
        apply sum_le_sum
        intro r hr
        obtain ⟨p,hp,he⟩ := mem_image.mp hr
        obtain ⟨hpr,hodd,_,hsq,_⟩ := factor_data v Q c hp
        rw [he] at hpr hodd hsq
        have ho : r ≠ 2 := by obtain ⟨a,ha⟩ := hodd; omega
        let K := H % r
        have hS : cofactors v Q c r ⊆ Ioc 0 (cap X / r) := by
          intro s hs
          obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
          exact mem_Ioc.mpr (fiber_data hu).2
        have h := SGCoFactorVariance.one_modulus (cap X) r K hpr ho (Nat.mod_lt _ hpr.pos).le
          hsq (cofactors v Q c r) hS (weight X r) (fun s hs => (hw r s hs).2) (fun _ => (1:ℝ))
        simp only [one_mul,one_pow,sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
        calc
          _ = ∑ s ∈ cofactors v Q c r, weight X r s * (∑ i : Fin K, sign r s i.val)^2 := by
            apply sum_congr rfl
            intro s _
            rw [block_remainder hpr ho s H,block,Fin.sum_univ_eq_sum_range]
          _ ≤ (2 * (cap X:ℝ) / r) * K := h
          _ ≤ (2 * (cap X:ℝ) / r) * r := by
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.mod_lt H hpr.pos).le) (by positivity)
          _ = _ := div_mul_cancel₀ _ (by exact_mod_cast hpr.ne_zero)
      _ = _ := by simp [mul_comm]

/-- A single threshold on the quadratic statistic detects a genuine pair
as soon as the bound on the composite contribution is smaller than H squared. -/
theorem blockEnergy_positive_iff {X H : ℕ} (v : Window X) (Q c : ℕ)
    (hgap : 2*(cap X : ℝ)*(active v Q c).card < (H : ℝ)^2) :
    (H : ℝ)^2 ≤ blockEnergy v Q c H ↔ 0 < (counts v Q c).prime := by
  obtain ⟨hl,hu⟩ := blockEnergy_bounds v Q c H
  constructor
  · intro h
    by_contra! hz
    have hn : (counts v Q c).prime = 0 := by omega
    rw [hn,Nat.cast_zero,zero_mul,zero_add] at hu
    exact hgap.not_ge (h.trans hu)
  · intro h
    have hone : (1:ℝ) ≤ (counts v Q c).prime := by exact_mod_cast h
    have hm : (H:ℝ)^2 ≤ (counts v Q c).prime * (H:ℝ)^2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hone (sq_nonneg (H:ℝ))
    exact hm.trans hl

end SGActualVariance
#print axioms SophieGermain.lower_from_sieve
#print axioms SophieGermain.upper_from_switching
#print axioms SophieGermain.finite_example
#print axioms SophieGermain.weighted_semiprime_log_upper
#print axioms SophieGermain.finite_minorant
#print axioms SophieGermain.finite_switch_with_error
#print axioms SophieGermain.upper_from_divisor_estimates
#print axioms SophieGermain.lower_from_integral_estimates
#print axioms SophieGermain.unbounded_surplus_iff
#print axioms SieveQuadrature.lowerDelayOriginal
#print axioms SieveQuadrature.zeroMarkTripleUpper
#print axioms SGMoment.two_moment_error
#print axioms SGMoment.fifth_error_margin
#print axioms SGHarmonic.bounded_remainder
#print axioms SophieGermain.original_oneMarkTripleUpper
#print axioms SieveMarkedIntegral.markedCoefficientUpper
#print axioms SophieGermain.lower_from_four_integral_estimates
#print axioms SophieGermain.switched_divisor_progression
#print axioms SGMoment.prime_input_moment_zero
#print axioms SophieGermain.original_zeroMarkTripleUpper
#print axioms SGMarkedChange.original_marked
#print axioms SophieGermain.lower_from_exponent_integrals
#print axioms SGUpperLocal.selberg_correction_product
#print axioms SGUpperLocal.selberg_weight_factorization
#print axioms SGUpperLocal.selberg_denominator_bound
#print axioms SGDivisorError.error_square
#print axioms SophieGermain.SwitchData.error_le_lcm_sum
#print axioms SGMoment.finite_pair_test_at_cardinality
#print axioms SophieGermain.upper_weighted_from_mean
#print axioms SophieGermain.selberg_correction_twelve_normalization
#print axioms SGOptimized.finite_upper
#print axioms SGOptimized.row_prime_upper_explicit
#print axioms SophieGermain.switched_tail_explicit
#print axioms SophieGermain.upper_from_raw_progressions
#print axioms SophieGermain.selberg_correction_even_modulus
#print axioms SGAdmissible.admissible_fraction
#print axioms SophieGermain.correction_modulus_normalization
#print axioms SGWeightMatch.denominator_eq_convolution
#print axioms SophieGermain.switchDenominator_log_bound
#print axioms SGTwoRoots.squarefree_discrepancy
#print axioms SGTwoSieve.interval_prime_pair_upper
#print axioms SGOddHarmonic.log_le_three_odd_squarefree_harmonic
#print axioms SGTwoDenom.denominator_dominates_square
#print axioms SophieGermain.interval_denominator_log_square
#print axioms SophieGermain.rough_window_upper
#print axioms SophieGermain.counts_window_upper
#print axioms SophieGermain.rough_moment_minorant
#print axioms SGNonunit.semiprime_nonunit_loss
#print axioms SophieGermain.uniform_window_moment
#print axioms SophieGermain.dyadic_pair_moment_limits
#print axioms SophieGermain.dyadic_positive_witness
#print axioms SophieGermain.fixed_moment_forces_restricted_pairs
#print axioms SophieGermain.weightedNonunitLoss_isLittleO
#print axioms SophieGermain.switchRemainder_unit_isLittleO
#print axioms SophieGermain.component_bounds_allow_zero
#print axioms SGMersenne.proper_factor
#print axioms SGMersenne.infinitely_many_composites
#print axioms SGFactorRoots.squarefree_discrepancy
#print axioms SGFactorSieve.affine_survivor_upper
#print axioms SGFactorSieve.affine_prime_pair_upper_wide
#print axioms SGFactorWindow.rows_card
#print axioms SGFactorWindow.dyadic_geometry
#print axioms SGFactorWindow.reciprocal_budget
#print axioms SGFactorSupport.Ew_reciprocal_budget
#print axioms SGFactorSupport.genuine_of_small_support
#print axioms SGGridPacking.free_edges_squared
#print axioms SGGridPacking.cell_packing
#print axioms SGFactorBands.dyadic_band_log_cube
#print axioms SGFactorBands.selected_bands_log_cube
#print axioms SGResidueRuns.correlation
#print axioms SGResidueRuns.run_bound
#print axioms SGResidueFilter.product_bound
#print axioms SGScreenedPairs.excess_bound
#print axioms SGScreenedPairs.polylog_excess
#print axioms SGDirectProgression.reduced
#print axioms SGDirectProgression.window_theta
#print axioms SGProductBoundary.total_error
#print axioms SGMobiusMass.negative_mass_zero
#print axioms SGMobiusMass.signed_lt_total_iff
#print axioms SGResidueRuns.real_gram
#print axioms SGCoFactorVariance.short_shift_variance
#print axioms SGActualVariance.actual_variance
#print axioms SGAffineSieve.affine_discrepancy
#print axioms SGAffineSieve.rough_window_upper
#print axioms SGTwoSieve.survivor_upper_scaled
#print axioms SGMarkedSieve.survivor
#print axioms SGSignWords.pass_two_iff_prime
#print axioms SGSignWords.passing_all_plus
#print axioms SGSignWords.inter_card
#print axioms SGSignWords.sum_excess_le
#print axioms SGSignWords.exists_sparse_word
#print axioms SGSignWords.two_screen_surplus
#print axioms SGSignWords.semiprime_unique_word
#print axioms SGSignWords.child_balance
#print axioms SGSignWords.semiprime_child_unique
#print axioms SGSignWords.semiprime_child_iff
#print axioms SophieGermain.squarefree_cleanup
#print axioms SophieGermain.squarefree_cleanup_power
#print axioms SGSignWords.semiprime_child_of_opposite_signs
#print axioms SGCoFactorVariance.block_remainder
#print axioms SGActualVariance.blockEnergy_bounds
#print axioms SGActualVariance.blockEnergy_positive_iff

namespace SGMersenne

/-- A composite companion supplies no prime divisor of the Mersenne number
at the same prime exponent. -/
theorem composite_companion_coprime {p : ℕ} (hp : p.Prime)
    (hq : ¬(2*p+1).Prime) : (2*p+1).Coprime (2^p-1) := by
  by_contra h
  obtain ⟨r,hr,hrq,hrm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  letI : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by
    rintro rfl
    omega
  have htwo : (2 : ZMod r) ≠ 0 := by
    change ¬((2:ℕ) : ZMod r) = 0
    rw [ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hr.two_le
    omega
  have hpow : (2 : ZMod r)^p = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2^p-1) r).mpr hrm
    rw [Nat.cast_sub (Nat.one_le_pow p 2 (by decide)), Nat.cast_pow,
      Nat.cast_two, Nat.cast_one, sub_eq_zero] at hz
    exact hz
  have hord : orderOf (2 : ZMod r) = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow) with h1 | h
    · have habs := orderOf_eq_one_iff.mp h1
      have hone : (1 : ZMod r) = 0 := by linear_combination habs
      exact (one_ne_zero hone).elim
    · exact h
  have hdiv := ZMod.orderOf_dvd_card_sub_one htwo
  rw [hord] at hdiv
  have hrge := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r-1) hdiv
  obtain ⟨k,hk⟩ := hrq
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k
    · simp at hk
    · exact hq (by simpa [hk] using hr)
  have hlarge : 2*r ≤ r*k := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left r hk2
  rw [← hk] at hlarge
  have := hr.two_le
  omega

/-- In the specified residue class, a nontrivial common factor detects a
genuine pair exactly. -/
theorem common_factor_iff_prime_companion {p : ℕ} (hp : p.Prime) (hm : p%4=3) :
    ¬(2*p+1).Coprime (2^p-1) ↔ (2*p+1).Prime := by
  constructor
  · intro h
    by_contra hq
    exact h (composite_companion_coprime hp hq)
  · intro hq
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨2*p+1,hq,dvd_refl _,companion_dvd hm hq⟩

end SGMersenne

#print axioms SGMersenne.composite_companion_coprime
#print axioms SGMersenne.common_factor_iff_prime_companion
