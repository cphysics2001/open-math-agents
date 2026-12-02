import Mathlib.Analysis.Complex.ExponentialBounds
import ChenTheorem.Lemma9.LinearSieve.MidPrimeSumLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import ChenTheorem.Lemma9.LinearSieve.MiddlePrimeErrors
import ChenTheorem.Lemma9.LinearSieve.RosserAsymptoticError
import ChenTheorem.Lemma9.LinearSieve.LowerSecondInterval
import ChenTheorem.Lemma9.LinearSieve.ShiftedSieveNormalization
import ChenTheorem.Lemma9.LinearSieve.PrimeSequence
import ChenTheorem.Lemma9.BombieriVinogradov.FinalEstimate
import ChenTheorem.Lemma9.BombieriVinogradov.PrimeWeights
import Mathlib.Tactic
import SophieGermainBounds

open Filter Real Finset Chen.BombieriVinogradov

namespace SGDoubledTheta

private theorem dilated_errors {x D Q : ℕ} (hQ : 0 < Q) (a : ℕ → ℕ) (s : Finset ℕ)
    (hs : ∀ d ∈ s, 1 ≤ d ∧ d ≤ D ∧ (a d).Coprime (Q*d)) :
    ∑ d ∈ s, |progressionTheta x (Q*d) (a d) - (x:ℝ) / (Q*d).totient| ≤
    ∑ m ∈ Icc 1 (Q*D), reducedThetaError x m (a (m/Q)) := by
  let f (m : ℕ) := reducedThetaError x m (a (m/Q))
  have hsub : s.image (fun d => Q*d) ⊆ Icc 1 (Q*D) := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    exact mem_Icc.mpr ⟨Nat.mul_pos hQ (hs d hd).1, Nat.mul_le_mul_left Q (hs d hd).2.1⟩
  calc
    _ = ∑ m ∈ s.image (fun d => Q*d), f m := by
      rw [Finset.sum_image (by intro i _ j _ h; exact Nat.eq_of_mul_eq_mul_left hQ h)]
      apply sum_congr rfl
      intro d hd
      simp [f, reducedThetaError, (hs d hd).2.2, hQ]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (by intro m _ _; exact reducedThetaError_nonneg ..)

/-- Arbitrary reduced residue choices in moduli `Q*d`, uniformly in both endpoints of
a dyadic subwindow. The same constants apply to all positive multipliers Q within the stated level. -/
theorem dyadic_theta_level_uniform (A : ℝ) (hA : 0<A) :
    ∃ B C : ℝ, 0<B ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ (Q lo hi D : ℕ) (s : Finset ℕ) (a : ℕ → ℕ),
    0 < Q →
    X ≤ lo → lo ≤ hi → hi ≤ 2*X →
    (Q*D:ℕ) ≤ Real.sqrt X/(Real.log (2*X:ℕ))^B →
    (∀ d ∈ s, 1 ≤ d ∧ d ≤ D ∧ (a d).Coprime (Q*d)) →
    ∑ d ∈ s, |(progressionTheta hi (Q*d) (a d) - progressionTheta lo (Q*d) (a d)) -
      ((hi-lo:ℕ):ℝ)/(Q*d).totient| ≤ C*X/(Real.log X)^A := by
  obtain ⟨B,C,hB,hC,hθ⟩ := thetaStatement_reduced_errors
    (thetaStatement_of_statement bombieriVinogradov) A hA
  obtain ⟨N,hθ'⟩ := eventually_atTop.1 hθ
  refine ⟨B,4*C,hB,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2] with X hN hX
  intro Q lo hi D s a hQ hxl hlohi hhi2 hlevel hs
  have hXpos : (0:ℝ) < X := by positivity
  have hlog : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have endpoint (y : ℕ) (h1 : X ≤ y) (h2 : y ≤ 2*X) :
      ∑ d ∈ s, |progressionTheta y (Q*d) (a d) - (y:ℝ)/(Q*d).totient| ≤ C*(2*X:ℕ)/(Real.log X)^A := by
    have h1' : (X:ℝ) ≤ y := by exact_mod_cast h1
    have h2' : (y:ℝ) ≤ (2*X:ℕ) := by exact_mod_cast h2
    have hl1 := Real.log_le_log hXpos h1'
    have hl2 := Real.log_le_log (hXpos.trans_le h1') h2'
    have hD : ((Q*D:ℕ):ℝ) ≤ Real.sqrt y/(Real.log y)^B := hlevel.trans
      (div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h1') (Real.rpow_pos_of_pos (hlog.trans_le hl1) _) (Real.rpow_le_rpow (hlog.le.trans hl1) hl2 hB.le))
    exact ((dilated_errors (x:=y) hQ a s hs).trans (hθ' y (hN.trans h1) (Q*D) hD (fun m => a (m/Q)))).trans
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2' hC.le) (Real.rpow_pos_of_pos hlog _) (Real.rpow_le_rpow hlog.le hl1 hA.le))
  calc
    _ ≤ ∑ d ∈ s, (|progressionTheta hi (Q*d) (a d) - (hi:ℝ)/(Q*d).totient| +
      |progressionTheta lo (Q*d) (a d) - (lo:ℝ)/(Q*d).totient|) := by
      apply sum_le_sum
      intro d _
      let m : ℝ := (Q*d).totient
      let u := progressionTheta hi (Q*d) (a d)
      let v := progressionTheta lo (Q*d) (a d)
      change |(u-v)-((hi-lo:ℕ):ℝ)/m| ≤ |u-(hi:ℝ)/m|+|v-(lo:ℝ)/m|
      rw [show (u-v)-((hi-lo:ℕ):ℝ)/m = (u-(hi:ℝ)/m)-(v-(lo:ℝ)/m) by rw [Nat.cast_sub hlohi]; ring]
      exact abs_sub _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply (add_le_add (endpoint hi (hxl.trans hlohi) hhi2) (endpoint lo hxl (hlohi.trans hhi2))).trans
      apply le_of_eq
      push_cast
      ring

/-- Arbitrary reduced residue choices in moduli `12*d`, uniformly in both endpoints of
a dyadic subwindow. The level is asymptotic to sqrt(X)/(12*log(X)^B). -/
theorem dyadic_theta_level (A : ℝ) (hA : 0<A) :
    ∃ B C : ℝ, 0<B ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ (lo hi D : ℕ) (s : Finset ℕ) (a : ℕ → ℕ),
    X ≤ lo → lo ≤ hi → hi ≤ 2*X →
    (12*D:ℕ) ≤ Real.sqrt X/(Real.log (2*X:ℕ))^B →
    (∀ d ∈ s, 1 ≤ d ∧ d ≤ D ∧ (a d).Coprime (12*d)) →
    ∑ d ∈ s, |(progressionTheta hi (12*d) (a d) - progressionTheta lo (12*d) (a d)) -
      ((hi-lo:ℕ):ℝ)/(12*d).totient| ≤ C*X/(Real.log X)^A := by
  obtain ⟨B,C,hB,hC,ht⟩ := dyadic_theta_level_uniform A hA
  refine ⟨B,C,hB,hC,?_⟩
  filter_upwards [ht] with X hx
  intro lo hi D s a
  exact hx 12 lo hi D s a (by decide)

end SGDoubledTheta

open Filter Finset Real SGDirectProgression

namespace SGDirectDistribution

/-- The total progression error for the actual weighted primes in any reduced class modulo a positive even Q,
uniform over every subwindow of `(X,2X]`, has arbitrary logarithmic savings. -/
theorem direct_mass_bv_uniform (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0<B ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ (Q c lo hi D : ℕ),
    0 < Q → 2 ∣ Q → c.Coprime Q →
    X ≤ lo → lo ≤ hi → hi ≤ 2*X →
    (Q*D:ℕ) ≤ Real.sqrt X/(Real.log (2*X:ℕ))^B →
    ∑ d ∈ (Icc 1 D).filter (Nat.Coprime Q),
      |directMass lo hi Q c d - ((hi-lo:ℕ):ℝ)/(Q*d).totient| ≤ C*X/(Real.log X)^A := by
  obtain ⟨B,C,hB,hC,ht⟩ := SGDoubledTheta.dyadic_theta_level_uniform A hA
  refine ⟨B,C,hB,hC,?_⟩
  filter_upwards [ht] with X ht
  intro Q c lo hi D hQ hEven hcQ h1 h2 h3 hD
  let s := (Icc 1 D).filter (Nat.Coprime Q)
  have hod {d : ℕ} (hd : Q.Coprime d) : Odd d :=
    Nat.coprime_two_left.mp (hd.coprime_dvd_left hEven)
  have hu := ht Q lo hi D s (residue Q c) hQ h1 h2 h3 hD (by
    intro d hd
    obtain ⟨hi, hc⟩ := mem_filter.mp hd
    exact ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,reduced hc (hod hc) hcQ⟩)
  apply le_trans (le_of_eq ?_) hu
  apply sum_congr rfl
  intro d hd
  have hc := (mem_filter.mp hd).2
  rw [window_theta lo hi h2 hc (hod hc)]
  rfl

/-- The total progression error for the actual weighted primes in the class `11 mod 12`,
uniform over every subwindow of `(X,2X]`, has arbitrary logarithmic savings. -/
theorem direct_mass_bv (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0<B ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ (lo hi D : ℕ),
    X ≤ lo → lo ≤ hi → hi ≤ 2*X →
    (12*D:ℕ) ≤ Real.sqrt X/(Real.log (2*X:ℕ))^B →
    ∑ d ∈ (Icc 1 D).filter (Nat.Coprime 12),
      |directMass lo hi 12 11 d - ((hi-lo:ℕ):ℝ)/(12*d).totient| ≤ C*X/(Real.log X)^A := by
  obtain ⟨B,C,hB,hC,ht⟩ := direct_mass_bv_uniform A hA
  refine ⟨B,C,hB,hC,?_⟩
  filter_upwards [ht] with X hx
  intro lo hi D
  exact hx 12 11 lo hi D (by decide) (by decide) (by decide)

#print axioms SGDoubledTheta.dyadic_theta_level_uniform
#print axioms direct_mass_bv_uniform
#print axioms direct_mass_bv

end SGDirectDistribution

namespace SGDirectRosser

open Finset Filter Real SGDirectProgression Chen.LinearSieve

/-- The actual logarithmic weight attached to the companion n=2p+1. -/
noncomputable def weight (Q c n : ℕ) : ℝ :=
  if (n/2).Prime ∧ n/2 ≡ c [MOD Q] then log (n/2 : ℕ) else 0

private theorem weight_nonneg (Q c n : ℕ) : 0 ≤ weight Q c n := by
  unfold weight
  split_ifs with hp
  · exact log_nonneg (by exact_mod_cast hp.1.one_le)
  · exact le_rfl

noncomputable def model (lo hi Q c : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) : BoundingSieve :=
  { primeDifferenceSieve 0 P hP hodd with
    support := (Ioc lo hi).image (fun p => 2*p+1)
    weights := weight Q c
    weights_nonneg := weight_nonneg Q c
    totalMass := ((hi-lo : ℕ) : ℝ) / Q.totient }

noncomputable def siftedMass (lo hi Q c : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ p ∈ Ioc lo hi, if p.Prime ∧ p ≡ c [MOD Q] ∧ (∏ r ∈ P, r).Coprime (2*p+1)
    then log p else 0

private theorem sum_companions (lo hi : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ (Ioc lo hi).image (fun p => 2*p+1), f n) =
      ∑ p ∈ Ioc lo hi, f (2*p+1) := by
  apply sum_image
  intro a _ b _ h
  change 2*a+1 = 2*b+1 at h
  omega

private theorem actual_multSum (lo hi Q c : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (ho : ∀ p ∈ P, 2 < p) (d : ℕ) :
    (model lo hi Q c P hp ho).multSum d = directMass lo hi Q c d := by
  change (∑ n ∈ (Ioc lo hi).image (fun p => 2*p+1), if d ∣ n then weight Q c n else 0) = _
  rw [sum_companions]
  apply sum_congr rfl
  intro p _
  have he : (2*p+1)/2 = p := by omega
  simp only [weight,he]
  split_ifs <;> simp_all

theorem actual_siftedSum (lo hi Q c : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (ho : ∀ p ∈ P, 2 < p) :
    (model lo hi Q c P hp ho).siftedSum = siftedMass lo hi Q c P := by
  change (∑ n ∈ (Ioc lo hi).image (fun p => 2*p+1),
    if (∏ r ∈ P,r).Coprime n then weight Q c n else 0) = _
  rw [sum_companions]
  apply sum_congr rfl
  intro p _
  have he : (2*p+1)/2 = p := by omega
  simp only [weight,he]
  split_ifs <;> simp_all

theorem actual_rem (lo hi Q c : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (ho : ∀ p ∈ P, 2 < p) (d : ℕ) (hd : Q.Coprime d) :
    (model lo hi Q c P hp ho).rem d =
      directMass lo hi Q c d - ((hi-lo : ℕ) : ℝ)/(Q*d).totient := by
  rw [BoundingSieve.rem,actual_multSum]
  change _ - primeDensity d * (((hi-lo : ℕ) : ℝ)/Q.totient) = _
  simp [Nat.totient_mul hd, div_eq_mul_inv, mul_comm, mul_assoc]

/-- Finite upper and lower Rosser polynomials on the very same prime progression
and dyadic interval as the total divisor error. -/
theorem finite_bounds (lo hi Q c z D : ℕ) (level : ℝ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (ho : ∀ p ∈ P, 2 < p) (hz : ∀ p ∈ P, p < z)
    (hc : Q.Coprime (∏ r ∈ P,r)) (hl : 1 < level) (hD : level ≤ D) :
    let M := ((hi-lo : ℕ) : ℝ)/Q.totient
    let E := ∑ d ∈ (Icc 1 D).filter (Nat.Coprime Q),
      |directMass lo hi Q c d - ((hi-lo : ℕ) : ℝ)/(Q*d).totient|
    M * rosserEval P primeDensity z false level - E ≤ siftedMass lo hi Q c P ∧
      siftedMass lo hi Q c P ≤ M * rosserEval P primeDensity z true level + E := by
  classical
  let S := model lo hi Q c P hp ho
  let err (d : ℕ) := |directMass lo hi Q c d - ((hi-lo : ℕ) : ℝ)/(Q*d).totient|
  have h := rosser_sieve_bounds_of_divisor_remainders S P hp rfl z hz level hl D hD err (by
    intro d hd _
    have hdiv : d ∣ ∏ r ∈ P,r := (Nat.mem_divisors.mp hd).1
    exact le_of_eq (congrArg abs (actual_rem lo hi Q c P hp ho d (hc.of_dvd_right hdiv))))
  have he : ∑ d ∈ S.prodPrimes.divisors.filter (fun d => d ≤ D), err d ≤
      ∑ d ∈ (Icc 1 D).filter (Nat.Coprime Q), err d := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨hm,hb⟩ := mem_filter.mp hd
      have hdiv : d ∣ ∏ r ∈ P,r := (Nat.mem_divisors.mp hm).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm,hb⟩,hc.of_dvd_right hdiv⟩
    · intros
      exact abs_nonneg _
  rw [show S.siftedSum = siftedMass lo hi Q c P from actual_siftedSum ..] at h
  exact ⟨(sub_le_sub_left he _).trans h.1, h.2.trans (_root_.add_le_add le_rfl he)⟩

/-- The Bombieri--Vinogradov estimate absorbs the finite Rosser remainders,
uniformly over all permitted residue classes, windows, sifting sets and levels. -/
theorem bounds_bv (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ Q c lo hi D z : ℕ,
      0 < Q → 2 ∣ Q → c.Coprime Q → X ≤ lo → lo ≤ hi → hi ≤ 2*X →
      (Q*D : ℕ) ≤ sqrt X/(log (2*X : ℕ))^B →
      ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (∀ p ∈ P, p < z) → Q.Coprime (∏ r ∈ P,r) → ∀ level : ℝ, 1 < level → level ≤ D →
      let M := ((hi-lo : ℕ) : ℝ)/Q.totient
      M * rosserEval P primeDensity z false level - C*X/(log X)^A ≤ siftedMass lo hi Q c P ∧
        siftedMass lo hi Q c P ≤ M * rosserEval P primeDensity z true level + C*X/(log X)^A := by
  obtain ⟨B,C,hB,hC,hbv⟩ := SGDirectDistribution.direct_mass_bv_uniform A hA
  refine ⟨B,C,hB,hC,?_⟩
  filter_upwards [hbv] with X hx
  intro Q c lo hi D z hQ he hc h1 h2 h3 hD P hp ho hz hcP level hl hlD
  have h := finite_bounds lo hi Q c z D level P hp ho hz hcP hl hlD
  have herr := hx Q c lo hi D hQ he hc h1 h2 h3 hD
  exact ⟨(sub_le_sub_left herr _).trans h.1, h.2.trans (_root_.add_le_add le_rfl herr)⟩

/-- The unweighted survivors in the given window, before removing repeated factors. -/
def siftedRows (lo hi Q c : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (Ioc lo hi).filter fun p => p.Prime ∧ p ≡ c [MOD Q] ∧ (∏ r ∈ P,r).Coprime (2*p+1)

/-- Logarithmic weights can be removed using just the two endpoints of the actual window. -/
theorem weight_bounds (lo hi Q c : ℕ) (P : Finset ℕ) (hlo : 0 < lo) :
    log lo * (siftedRows lo hi Q c P).card ≤ siftedMass lo hi Q c P ∧
    siftedMass lo hi Q c P ≤ log hi * (siftedRows lo hi Q c P).card := by
  classical
  have he : siftedMass lo hi Q c P = ∑ p ∈ siftedRows lo hi Q c P, log p := by
    unfold siftedMass siftedRows
    rw [sum_filter]
  rw [he]
  have hl (p : ℕ) (hp : p ∈ siftedRows lo hi Q c P) : lo < p ∧ p ≤ hi :=
    mem_Ioc.mp (mem_filter.mp hp).1
  constructor
  · calc
      _ = ∑ _p ∈ siftedRows lo hi Q c P, log (lo : ℝ) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum (fun p hp => log_le_log (by exact_mod_cast hlo)
        (by exact_mod_cast (hl p hp).1.le))
  · calc
      _ ≤ ∑ _p ∈ siftedRows lo hi Q c P, log (hi : ℝ) := sum_le_sum (fun p hp =>
        log_le_log (by exact_mod_cast (hlo.trans (hl p hp).1)) (by exact_mod_cast (hl p hp).2))
      _ = _ := by simp [mul_comm]

end SGDirectRosser

#print axioms SGDirectRosser.actual_rem
#print axioms SGDirectRosser.bounds_bv
#print axioms SGDirectRosser.weight_bounds

namespace SGDirectRosser

open Finset Filter Real Chen Chen.LinearSieve

/-- Every odd sifting prime up to z whose divisibility remains variable in the class. -/
noncomputable def directPrimes (Q z : ℕ) : Finset ℕ :=
  (oddPrimesLE z).filter (fun p => ¬ p ∣ Q)

theorem directPrimes_spec (Q z : ℕ) :
    (∀ p ∈ directPrimes Q z, p.Prime) ∧ (∀ p ∈ directPrimes Q z, 2 < p) ∧
    (∀ p ∈ directPrimes Q z, p < z+1) ∧ Q.Coprime (∏ p ∈ directPrimes Q z,p) := by
  classical
  refine ⟨fun _ hp => oddPrimesLE_prime (mem_filter.mp hp).1,
    fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2, fun _ hp => ?_, ?_⟩
  · exact Nat.lt_succ_of_le (Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  · apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hz,hn⟩ := mem_filter.mp hp
    exact ((oddPrimesLE_prime hz).coprime_iff_not_dvd.mpr hn).symm

theorem direct_product (Q z : ℕ) :
    sieveProduct (directPrimes Q z) primeDensity (z+1) = primeSieveProduct Q z :=
  sieveProduct_eq_prod _ _ _ (directPrimes_spec Q z).2.2.1

/-- The actual finite density factor of the direct sieve has the fixed-modulus
Mertens limit at power cutoffs. -/
theorem direct_product_power_tendsto (Q : ℕ) (hQ : Q ≠ 0) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x : ℕ =>
      let z := powerSieveCutoff a x
      (sieveProduct (directPrimes Q z) primeDensity (z+1) / chenConst Q) * log x)
      atTop (nhds (2 * exp (-eulerMascheroniConstant) / a)) := by
  simpa only [direct_product] using primeSieveProduct_fixed_power_normalized_tendsto Q hQ a ha

/-- For an admissible companion class, these rows are exactly those whose
companion has no prime divisor at most z, including primes dividing Q and 2. -/
theorem mem_direct_rows {p lo hi Q c z : ℕ} (hc : (2*c+1).Coprime Q) :
    p ∈ siftedRows lo hi Q c (directPrimes Q z) ↔
      lo < p ∧ p ≤ hi ∧ p.Prime ∧ p ≡ c [MOD Q] ∧
        ∀ r : ℕ, r.Prime → r ≤ z → ¬ r ∣ 2*p+1 := by
  classical
  constructor
  · intro hp
    obtain ⟨hi',hp,hm,hcop⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi'
    refine ⟨hlo,hhi,hp,hm,?_⟩
    intro r hr hrz
    by_cases hr2 : r = 2
    · subst r
      omega
    by_cases hrQ : r ∣ Q
    · have heq : 2*p+1 ≡ 2*c+1 [MOD Q] :=
        ((Nat.ModEq.refl (2:ℕ)).mul hm).add (Nat.ModEq.refl 1)
      have hcop' : (2*p+1).Coprime Q := by
        simpa only [Nat.coprime_iff_gcd_eq_one, heq.gcd_eq] using hc
      exact hr.coprime_iff_not_dvd.mp (hcop'.of_dvd_right hrQ).symm
    · have hrmem : r ∈ directPrimes Q z :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hrz,hr⟩,
          Nat.lt_of_le_of_ne hr.two_le (Ne.symm hr2)⟩,hrQ⟩
      exact hr.coprime_iff_not_dvd.mp ((Nat.coprime_prod_left_iff.mp hcop) r hrmem)
  · rintro ⟨hl,hh,hp,hm,hr⟩
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨hl,hh⟩,hp,hm,Nat.coprime_prod_left_iff.mpr ?_⟩
    intro r hrmem
    have hs := directPrimes_spec Q z
    exact (hs.1 r hrmem).coprime_iff_not_dvd.mpr
      (hr r (hs.1 r hrmem) (Nat.lt_succ_iff.mp (hs.2.2.1 r hrmem)))

end SGDirectRosser

#print axioms SGDirectRosser.direct_product_power_tendsto
#print axioms SGDirectRosser.mem_direct_rows

namespace SGDirectRosser

open Finset Filter Real Chen.LinearSieve

/-- The two actual Rosser polynomials bound the *unweighted* number of prime rows
with an unsieved companion. Each endpoint logarithm appears on its natural side. -/
theorem direct_count_bounds_bv (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ Q c lo hi D z : ℕ,
      0 < Q → 2 ∣ Q → c.Coprime Q → X ≤ lo → lo ≤ hi → hi ≤ 2*X →
      (Q*D : ℕ) ≤ sqrt X/(log (2*X : ℕ))^B → ∀ level : ℝ, 1 < level → level ≤ D →
      let P := directPrimes Q z
      let M := ((hi-lo : ℕ) : ℝ)/Q.totient
      let n : ℝ := (siftedRows lo hi Q c P).card
      M * rosserEval P primeDensity (z+1) false level - C*X/(log X)^A ≤ log hi * n ∧
        log lo * n ≤ M * rosserEval P primeDensity (z+1) true level + C*X/(log X)^A := by
  obtain ⟨B,C,hB,hC,hbv⟩ := bounds_bv A hA
  refine ⟨B,C,hB,hC,?_⟩
  filter_upwards [hbv,eventually_ge_atTop (1 : ℕ)] with X hx hx1
  intro Q c lo hi D z hQ he hc h1 h2 h3 hD level hl hlD
  obtain ⟨hp,ho,hz,hcop⟩ := directPrimes_spec Q z
  have h := hx Q c lo hi D (z+1) hQ he hc h1 h2 h3 hD (directPrimes Q z) hp ho hz hcop
    level hl hlD
  have hw := weight_bounds lo hi Q c (directPrimes Q z) (by omega)
  exact ⟨h.1.trans hw.2,hw.1.trans h.2⟩

/-- A uniform estimate for the lower polynomial on the specified region of level
and cutoff transfers to the ordinary companion count, with its actual local product. -/
theorem transfer_lower (A : ℝ) (hA : 0 < A) (region : ℝ → ℕ → Prop)
    (profile : ℝ → ℕ → ℝ)
    (hprofile : ∀ᶠ L : ℝ in atTop, ∀ z, region L z → ∀ Q,
      primeSieveProduct Q z * profile L z ≤
        rosserEval (directPrimes Q z) primeDensity (z+1) false L) :
    ∃ B C L₀ : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ Q c lo hi D z : ℕ,
      0 < Q → 2 ∣ Q → c.Coprime Q → X ≤ lo → lo ≤ hi → hi ≤ 2*X →
      (Q*D : ℕ) ≤ sqrt X/(log (2*X : ℕ))^B → ∀ L : ℝ,
      1 < L → L ≤ D → L₀ ≤ L → region L z →
      let M := ((hi-lo : ℕ) : ℝ)/Q.totient
      M * (primeSieveProduct Q z * profile L z) - C*X/(log X)^A ≤
        log hi * (siftedRows lo hi Q c (directPrimes Q z)).card := by
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.1 hprofile
  obtain ⟨B,C,hB,hC,hbv⟩ := direct_count_bounds_bv A hA
  refine ⟨B,C,L₀,hB,hC,?_⟩
  filter_upwards [hbv] with X hx
  intro Q c lo hi D z hQ he hc h1 h2 h3 hD L hl hlD hL hr
  have h := (hx Q c lo hi D z hQ he hc h1 h2 h3 hD L hl hlD).1
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (hL₀ L hL z hr Q) (by positivity)) _).trans h

/-- The corresponding transfer of a uniform upper envelope. The compact parameter
region can differ from the one used for the lower sieve. -/
theorem transfer_upper (A : ℝ) (hA : 0 < A) (region : ℝ → ℕ → Prop)
    (profile : ℝ → ℕ → ℝ)
    (hprofile : ∀ᶠ L : ℝ in atTop, ∀ z, region L z → ∀ Q,
      rosserEval (directPrimes Q z) primeDensity (z+1) true L ≤
        primeSieveProduct Q z * profile L z) :
    ∃ B C L₀ : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ Q c lo hi D z : ℕ,
      0 < Q → 2 ∣ Q → c.Coprime Q → X ≤ lo → lo ≤ hi → hi ≤ 2*X →
      (Q*D : ℕ) ≤ sqrt X/(log (2*X : ℕ))^B → ∀ L : ℝ,
      1 < L → L ≤ D → L₀ ≤ L → region L z →
      let M := ((hi-lo : ℕ) : ℝ)/Q.totient
      log lo * (siftedRows lo hi Q c (directPrimes Q z)).card ≤
        M * (primeSieveProduct Q z * profile L z) + C*X/(log X)^A := by
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.1 hprofile
  obtain ⟨B,C,hB,hC,hbv⟩ := direct_count_bounds_bv A hA
  refine ⟨B,C,L₀,hB,hC,?_⟩
  filter_upwards [hbv] with X hx
  intro Q c lo hi D z hQ he hc h1 h2 h3 hD L hl hlD hL hr
  have h := (hx Q c lo hi D z hQ he hc h1 h2 h3 hD L hl hlD).2
  exact h.trans (_root_.add_le_add (mul_le_mul_of_nonneg_left (hL₀ L hL z hr Q) (by positivity))
    le_rfl)

end SGDirectRosser

#print axioms SGDirectRosser.direct_count_bounds_bv
#print axioms SGDirectRosser.transfer_lower
#print axioms SGDirectRosser.transfer_upper

namespace SGDirectRosser

open SophieGermain Finset Filter Real Chen.LinearSieve

/-- The ordinary sieve removes r strictly below the real roughness threshold. -/
noncomputable def roughCutoff (X : ℕ) : ℕ := ⌈(cap X : ℝ)^(19/200 : ℝ)⌉₊ - 1

theorem roughCutoff_spec (X r : ℕ) :
    r ≤ roughCutoff X ↔ r^200 < (cap X)^19 := by
  let y := (cap X : ℝ)^(19/200 : ℝ)
  have hx : (0:ℝ) < cap X := by change (0:ℝ) < ((4*X+1:ℕ):ℝ); positivity
  have hy : 0 < y := Real.rpow_pos_of_pos hx _
  have hc : 0 < ⌈y⌉₊ := Nat.ceil_pos.mpr hy
  change r ≤ ⌈y⌉₊ - 1 ↔ _
  rw [show r ≤ ⌈y⌉₊ - 1 ↔ r < ⌈y⌉₊ by omega,Nat.lt_ceil]
  rw [← Real.rpow_lt_rpow_iff (Nat.cast_nonneg r) hy.le (by norm_num : (0:ℝ) < 200)]
  dsimp only [y]
  rw [← Real.rpow_mul hx.le,show (19/200:ℝ)*200 = (19:ℝ) by norm_num]
  norm_cast

/-- The ordinary direct sieve at its exact integer cutoff supplies precisely the
raw rows used by the main formalization, including the possible equality endpoint. -/
theorem direct_rows_eq_raw {X : ℕ} (v : Window X) (Q c : ℕ)
    (hc : c < Q) (hadm : (2*c+1).Coprime Q) :
    siftedRows v.lo v.hi Q c (directPrimes Q (roughCutoff X)) = rawRoughRows v Q c := by
  classical
  ext p
  rw [mem_direct_rows hadm]
  have hcn : companion p ≠ 0 := by simp [companion]
  have hmod : p ≡ c [MOD Q] ↔ p % Q = c := by
    change p % Q = c % Q ↔ _
    rw [Nat.mod_eq_of_lt hc]
  constructor
  · rintro ⟨hl,hh,hp,hm,hrough⟩
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hh⟩,hp,hmod.mp hm,?_⟩
    intro r hr
    obtain ⟨hprime,hd⟩ := (Nat.mem_primeFactorsList hcn).mp hr
    exact le_of_not_gt (fun hlt => hrough r hprime ((roughCutoff_spec X r).mpr hlt) hd)
  · intro h
    obtain ⟨hI,hp,hm,hrough⟩ := mem_filter.mp h
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hI
    refine ⟨hl,hh,hp,hmod.mpr hm,?_⟩
    intro r hprime hr hd
    have hfac : r ∈ factors p := (Nat.mem_primeFactorsList hcn).mpr ⟨hprime,hd⟩
    exact ((roughCutoff_spec X r).mp hr).not_ge (hrough r hfac)

/-- The direct lower Rosser estimate for the original project rough count,
with separate finite-level and squarefree losses. -/
theorem original_rough_lower_bv (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (v : Window X) (Q c D : ℕ), 0 < Q → 2 ∣ Q → c.Coprime Q → c < Q →
      (2*c+1).Coprime Q → 2 ≤ (cap X : ℝ)^(19/200 : ℝ) →
      (Q*D : ℕ) ≤ sqrt X/(log (2*X : ℕ))^B → ∀ L : ℝ, 1 < L → L ≤ D →
      let z := roughCutoff X
      let M := ((v.hi-v.lo : ℕ) : ℝ)/Q.totient
      M * rosserEval (directPrimes Q z) primeDensity (z+1) false L - C*X/(log X)^A ≤
        log v.hi * ((counts v Q c).rough + 2*(cap X : ℝ)^(181/200 : ℝ)) := by
  obtain ⟨B,C,hB,hC,hbv⟩ := direct_count_bounds_bv A hA
  refine ⟨B,C,hB,hC,?_⟩
  filter_upwards [hbv,eventually_ge_atTop (1 : ℕ)] with X hx hx1
  intro v Q c D hQ he hc hc' hadm hlg hD L hL hlD
  have h := (hx Q c v.lo v.hi D (roughCutoff X) hQ he hc v.left v.ordered v.right hD L hL hlD).1
  have hrows := direct_rows_eq_raw v Q c hc' hadm
  rw [hrows] at h
  apply h.trans (mul_le_mul_of_nonneg_left (squarefree_cleanup_power v Q c hlg) _)
  exact log_nonneg (by exact_mod_cast hx1.trans (v.left.trans v.ordered))

end SGDirectRosser

#print axioms SGDirectRosser.roughCutoff_spec
#print axioms SGDirectRosser.direct_rows_eq_raw
#print axioms SGDirectRosser.original_rough_lower_bv

namespace SGDirectRosser

private noncomputable def extendedTwinFactor (n : ℕ) : ℝ :=
  if 2 < n ∧ n.Prime then 1 - 1 / ((n : ℝ) - 1)^2 else 1

private theorem hasProd_extendedTwinFactor : HasProd extendedTwinFactor Chen.twinConst := by
  have h : HasProd (extendedTwinFactor ∘ (↑) : { n : ℕ | n.Prime } → ℝ) Chen.twinConst := by
    rw [Chen.twinConst_eq_tprod_twinLocalFactor]
    apply Chen.multipliable_twinLocalFactor.hasProd.congr_fun
    intro p
    by_cases h : 2 < (p : ℕ) <;>
      simp [extendedTwinFactor, Chen.twinLocalFactor, Chen.twinFactorIncrement, p.property, h,
        sub_eq_add_neg, neg_div, one_div]
  apply (hasProd_subtype_iff_mulIndicator.mp h).congr_fun
  intro n
  by_cases h : n.Prime <;> simp [Set.mulIndicator, extendedTwinFactor, h]

private theorem partial_eq_extended_product (n : ℕ) :
    SophieGermain.partialConstant n = ∏ i ∈ range (n+3), extendedTwinFactor i := by
  induction n with
  | zero => norm_num [SophieGermain.partialConstant, prod_range_succ, extendedTwinFactor]
  | succ n ih =>
    rw [show n.succ+3 = n+3+1 by omega, prod_range_succ, ← ih]
    change SophieGermain.partialConstant n *
      (if (n+3).Prime then 1 - 1 / ((n:ℝ)+2)^2 else 1) = _
    congr 1
    simp [extendedTwinFactor, show 2 < n+3 by omega, show (n:ℝ)+3-1 = n+2 by ring]

/-- The infimum of the project's finite twin-prime products equals Chen's infinite product. -/
theorem chen_twinConst_eq : Chen.twinConst = SophieGermain.twinConstant := by
  have h := hasProd_extendedTwinFactor.tendsto_prod_nat.comp (tendsto_add_atTop_nat 3)
  apply tendsto_nhds_unique _ SophieGermain.partialConstant_tendsto
  change Tendsto (fun n : ℕ => ∏ i ∈ range (n+3), extendedTwinFactor i) atTop (nhds _) at h
  simpa only [← partial_eq_extended_product] using h

/-- The progression normalization agrees for every positive modulus, including odd moduli. -/
theorem chenConst_div_totient_eq (Q : ℕ) (hQ : 0 < Q) :
    Chen.chenConst Q / Q.totient = SophieGermain.twinConstant / SophieGermain.admissibleClasses Q := by
  have hcoef : (SophieGermain.admissibleClasses Q : ℝ) / Q.totient =
      ∏ p ∈ Q.primeFactors.erase 2, ((p:ℝ)-2)/(p-1) := SGAdmissible.admissible_fraction hQ.ne'
  have hphi : (Q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hQ).ne'
  have hset : Q.primeFactors.filter (2 < ·) = Q.primeFactors.erase 2 := by
    ext p
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hp, h⟩
      exact ⟨ne_of_gt h, hp⟩
    · rintro ⟨h, hp⟩
      exact ⟨hp, lt_of_le_of_ne (Nat.prime_of_mem_primeFactors hp).two_le h.symm⟩
  have hprod : (∏ p ∈ Q.primeFactors.erase 2, ((p:ℝ)-1)/(p-2)) =
      (∏ p ∈ Q.primeFactors.erase 2, ((p:ℝ)-2)/(p-1))⁻¹ := by
    rw [← prod_inv_distrib]
    simp only [inv_div]
  rw [Chen.chenConst, hset, hprod, chen_twinConst_eq, (div_eq_iff hphi).mp hcoef]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem chenConst_twelve_normalization :
    Chen.chenConst 12 / Nat.totient 12 = SophieGermain.twinConstant / 2 := by
  rw [chenConst_div_totient_eq 12 (by decide), show SophieGermain.admissibleClasses 12 = 2 by decide]
  norm_num

/-- The fixed-progression Mertens limit for the direct sieve in the normalization
of `SophieGermain.scale`, for every positive power cutoff. -/
theorem direct_product_class_limit (Q : ℕ) (hQ : 0 < Q) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x : ℕ =>
      let z := Chen.LinearSieve.powerSieveCutoff a x
      Chen.LinearSieve.sieveProduct (directPrimes Q z) Chen.LinearSieve.primeDensity (z+1) *
        Real.log x / Q.totient) atTop
        (nhds ((2 * SophieGermain.twinConstant / SophieGermain.admissibleClasses Q) *
          (Real.exp (-Real.eulerMascheroniConstant) / a))) := by
  have hc : Chen.chenConst Q ≠ 0 := (Chen.twinConst_pos.trans_le (Chen.twinConst_le_chenConst Q)).ne'
  have hphi : (Q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hQ).ne'
  have h := (direct_product_power_tendsto Q hQ.ne' a ha).mul_const (Chen.chenConst Q / Q.totient)
  have hval : (2 * Real.exp (-Real.eulerMascheroniConstant) / a) * (Chen.chenConst Q / Q.totient) =
      (2 * SophieGermain.twinConstant / SophieGermain.admissibleClasses Q) *
        (Real.exp (-Real.eulerMascheroniConstant) / a) := by
    rw [chenConst_div_totient_eq Q hQ]
    ring
  rw [← hval]
  apply h.congr' (Eventually.of_forall ?_)
  intro x
  dsimp only
  field_simp [hc, hphi]

end SGDirectRosser

#print axioms SGDirectRosser.chen_twinConst_eq
#print axioms SGDirectRosser.chenConst_div_totient_eq
#print axioms SGDirectRosser.chenConst_twelve_normalization
#print axioms SGDirectRosser.direct_product_class_limit

namespace SGDirectRosser

open SophieGermain Finset Filter Real Chen Chen.LinearSieve
open scoped Topology

private theorem cap_top : Tendsto (fun X : ℕ => (cap X : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun X => by exact_mod_cast (show X ≤ cap X by unfold cap; omega))
    tendsto_natCast_atTop_atTop

private theorem y_top : Tendsto (fun X : ℕ => (cap X : ℝ)^(19/200 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (19/200 : ℝ))).comp cap_top

theorem cutoff_top : Tendsto roughCutoff atTop atTop := by
  apply tendsto_atTop.2
  intro n
  have hh := y_top.eventually (eventually_gt_atTop (n : ℝ))
  filter_upwards [hh] with X hX
  have hl : n < ⌈(cap X : ℝ)^(19/200 : ℝ)⌉₊ := Nat.lt_ceil.mpr hX
  unfold roughCutoff
  omega

private theorem cutoff_sandwich {X : ℕ} (hx : 2 ≤ (cap X : ℝ)^(19/200 : ℝ)) :
    (roughCutoff X : ℝ) ≤ (cap X : ℝ)^(19/200 : ℝ) ∧
    (cap X : ℝ)^(19/200 : ℝ) ≤ 2*(roughCutoff X : ℝ) := by
  let y := (cap X : ℝ)^(19/200 : ℝ)
  have hy : 0 < y := lt_of_lt_of_le (by norm_num) hx
  have h1 : 1 ≤ ⌈y⌉₊ := Nat.ceil_pos.mpr hy
  have he : (roughCutoff X : ℝ)+1 = (⌈y⌉₊ : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel h1
  have hl := Nat.le_ceil y
  have hu := Nat.ceil_lt_add_one hy.le
  change (roughCutoff X : ℝ) ≤ y ∧ y ≤ 2*(roughCutoff X : ℝ)
  change 2 ≤ y at hx
  constructor <;> linarith

theorem log_cutoff_ratio :
    Tendsto (fun X : ℕ => log (roughCutoff X) / log (cap X)) atTop (𝓝 (19/200 : ℝ)) := by
  have hzero : Tendsto (fun X : ℕ => log 2 / log (cap X)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp cap_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun X : ℕ => 19/200 - log 2/log (cap X))
    (h := fun _ : ℕ => (19/200 : ℝ)) (by simpa using tendsto_const_nhds.sub hzero)
    tendsto_const_nhds
  all_goals
    filter_upwards [y_top.eventually (eventually_ge_atTop 2),
      cutoff_top.eventually (eventually_ge_atTop 1), cap_top.eventually (eventually_gt_atTop 1)]
      with X hX hz hc
    have hh := cutoff_sandwich hX
    have hpos := log_pos hc
    have hzpos : 0 < (roughCutoff X : ℝ) := by exact_mod_cast hz
    have hlog := log_rpow (zero_lt_one.trans hc) (19/200:ℝ)
  · have h := log_le_log (rpow_pos_of_pos (zero_lt_one.trans hc) _) hh.2
    rw [hlog,log_mul (by norm_num) hzpos.ne'] at h
    apply (le_div_iff₀ hpos).2
    field_simp
    linarith
  · have h := log_le_log hzpos hh.1
    rw [hlog] at h
    exact (div_le_iff₀ hpos).2 h

theorem product_log_cap (Q : ℕ) (hQ : Q ≠ 0) :
    Tendsto (fun X : ℕ => primeSieveProduct Q (roughCutoff X) * log (cap X))
      atTop (𝓝 (2*exp (-eulerMascheroniConstant)*chenConst Q / (19/200))) := by
  have h₀ := primeSieveProduct_fixed_log_normalized_tendsto Q hQ roughCutoff cutoff_top
  have hc : chenConst Q ≠ 0 := (twinConst_pos.trans_le (twinConst_le_chenConst Q)).ne'
  have hh := (h₀.mul_const (chenConst Q)).div log_cutoff_ratio (by norm_num)
  apply hh.congr'
  filter_upwards [cutoff_top.eventually (eventually_ge_atTop 2),
    cap_top.eventually (eventually_gt_atTop 1)] with X hz hcap
  have hzlog : log (roughCutoff X) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < roughCutoff X by omega))).ne'
  have hclog : log (cap X) ≠ 0 := (log_pos hcap).ne'
  change ((_ / chenConst Q * log (roughCutoff X) * chenConst Q) / (log (roughCutoff X)/log (cap X))) = _
  field_simp

end SGDirectRosser

namespace SGDirectRosser

open SophieGermain Finset Filter Real Chen.LinearSieve
open scoped Topology

/-- The real level is chosen so the Rosser parameter is exactly s. The integer
ceiling supplies the discriminator range for Bombieri--Vinogradov. -/
noncomputable def parameterLevel (X : ℕ) (s : ℝ) : ℝ := ((roughCutoff X : ℝ)+1)^s

theorem parameterLevel_exact {X : ℕ} (hz : 1 ≤ roughCutoff X) (s : ℝ) :
    sieveParameter (parameterLevel X s) (roughCutoff X + 1) = s := by
  have hb : 1 < (roughCutoff X : ℝ)+1 := by exact_mod_cast (show 1 < roughCutoff X+1 by omega)
  unfold sieveParameter parameterLevel
  rw [log_rpow (zero_lt_one.trans hb)]
  exact mul_div_cancel_right₀ _ (log_pos hb).ne'

theorem parameterLevel_top (s : ℝ) (hs : 0 < s) : Tendsto (fun X => parameterLevel X s) atTop atTop :=
  (tendsto_rpow_atTop hs).comp
    (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp cutoff_top))

theorem parameterLevel_bv (Q : ℕ) (hQ : 0 < Q) (s B : ℝ) (hs : 0 < s)
    (hs' : s < 100/19) (hB : 0 ≤ B) :
    ∀ᶠ X : ℕ in atTop,
      (Q*⌈parameterLevel X s⌉₊ : ℕ) ≤ sqrt X/(log (2*X : ℕ))^B := by
  let α : ℝ := 19/200
  let δ := 1/2 - α*s
  let K := 6*(Q:ℝ)*(2:ℝ)^s
  have hδ : 0 < δ := by dsimp [δ,α]; linarith
  have hK : 0 < K := by dsimp [K]; positivity
  have top : Tendsto (fun X : ℕ => (cap X : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun X => by exact_mod_cast (show X ≤ cap X by unfold cap; omega))
      tendsto_natCast_atTop_atTop
  have hlog := ((isLittleO_log_rpow_rpow_atTop B hδ).comp_tendsto top).bound (inv_pos.mpr hK)
  filter_upwards [hlog,eventually_ge_atTop (2:ℕ),
    (parameterLevel_top s hs).eventually (eventually_ge_atTop 1)] with X hl hx hlev
  let x : ℝ := cap X
  have hx1 : 1 ≤ x := by dsimp only [x]; exact_mod_cast (show 1 ≤ cap X by unfold cap; omega)
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hY : 1 ≤ x^α := one_le_rpow hx1 (by dsimp [α]; norm_num)
  have hceil : (⌈parameterLevel X s⌉₊ : ℝ) ≤ 2*parameterLevel X s := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hlev)]
  have hcut : (roughCutoff X : ℝ)+1 ≤ 2*x^α := by
    have hnat : 1 ≤ ⌈x^α⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans_le hY)
    have heq : (roughCutoff X : ℝ)+1 = (⌈x^α⌉₊ : ℝ) := by exact_mod_cast Nat.sub_add_cancel hnat
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hY)]
  have hL : parameterLevel X s ≤ (2:ℝ)^s*x^(α*s) := by
    unfold parameterLevel
    rw [rpow_mul hx0.le,← mul_rpow (by norm_num : (0:ℝ) ≤ 2) (rpow_nonneg hx0.le _)]
    exact rpow_le_rpow (by positivity) hcut hs.le
  have harg : 1 < (2*X:ℕ) := by omega
  have hlg : 0 < log (2*X:ℕ) := log_pos (by exact_mod_cast harg)
  have hlcomp : (log (2*X:ℕ))^B ≤ (log x)^B := by
    apply rpow_le_rpow hlg.le _ hB
    apply log_le_log (by positivity)
    dsimp only [x]
    exact_mod_cast (show 2*X ≤ cap X by unfold cap; omega)
  change ‖(log x)^B‖ ≤ K⁻¹ * ‖x^δ‖ at hl
  rw [norm_of_nonneg (rpow_nonneg (log_nonneg hx1) _),
    norm_of_nonneg (rpow_nonneg hx0.le _)] at hl
  have hmul : (6*(Q:ℝ)*(2:ℝ)^s*x^(α*s))*(log (2*X:ℕ))^B ≤ sqrt x := by
    rw [sqrt_eq_rpow, show (1/2:ℝ) = α*s+δ by dsimp [δ]; ring, rpow_add hx0]
    have hb : K*(log (2*X:ℕ))^B ≤ x^δ := by
      calc
        _ ≤ K*(K⁻¹*x^δ) := mul_le_mul_of_nonneg_left (hlcomp.trans hl) hK.le
        _ = _ := by field_simp
    have h := mul_le_mul_of_nonneg_left hb (rpow_nonneg hx0.le (α*s))
    dsimp only [K] at h
    linarith only [h]
  have hroot : sqrt x ≤ 3*sqrt X := by
    have hc : x ≤ 9*(X:ℝ) := by dsimp only [x]; exact_mod_cast (show cap X ≤ 9*X by unfold cap; omega)
    nlinarith [sq_sqrt hx0.le,sq_sqrt (show 0 ≤ (X:ℝ) by positivity),
      sqrt_nonneg x,sqrt_nonneg (X:ℝ)]
  apply (le_div_iff₀ (rpow_pos_of_pos hlg _)).2
  rw [Nat.cast_mul]
  calc
    _ ≤ (Q:ℝ)*(2*((2:ℝ)^s*x^(α*s)))*(log (2*X:ℕ))^B := by gcongr; exact hceil.trans (by gcongr)
    _ ≤ sqrt X := by linarith only [hmul,hroot]

end SGDirectRosser

namespace SGDirectRosser

open SophieGermain Filter Real
open scoped Topology

private theorem real_cap_top : Tendsto (fun X : ℕ => (cap X:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun X => by exact_mod_cast (show X ≤ cap X by unfold cap; omega))
    tendsto_natCast_atTop_atTop

theorem log_cap_ratio : Tendsto (fun X : ℕ => log (cap X)/log X) atTop (𝓝 1) := by
  have ht : Tendsto (fun X : ℕ => log 5/log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (1:ℝ))
    (h := fun X : ℕ => log 5/log X + 1) tendsto_const_nhds (by simpa using ht.add_const 1)
  all_goals
    filter_upwards [eventually_ge_atTop (2:ℕ)] with X hX
    have hp : (1:ℝ) < X := by exact_mod_cast hX
    have hl := log_pos hp
  · apply (le_div_iff₀ hl).2
    rw [one_mul]
    exact log_le_log (zero_lt_one.trans hp) (by exact_mod_cast (show X ≤ cap X by unfold cap; omega))
  · have hc : (cap X:ℝ) ≤ 5*X := by exact_mod_cast (show cap X ≤ 5*X by unfold cap; omega)
    have h := log_le_log (show (0:ℝ)<cap X by unfold cap; positivity) hc
    rw [log_mul (by norm_num) (zero_lt_one.trans hp).ne'] at h
    rw [← div_self hl.ne', ← add_div]
    exact (div_le_div_iff_of_pos_right hl).2 h

theorem bv_error_zero (C : ℝ) :
    Tendsto (fun X : ℕ => C*log (cap X)/(log X)^4) atTop (𝓝 0) := by
  have ht : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := ((log_cap_ratio.const_mul C).div_atTop ((tendsto_pow_atTop (α := ℝ) (by decide : 3 ≠ 0)).comp ht))
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with X hx
  have hp : log (X:ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < X by omega))).ne'
  change (C*(log (cap X)/log X))/(log X)^3 = _
  field_simp

theorem cleanup_error_zero :
    Tendsto (fun X : ℕ => 2*(cap X : ℝ)^(181/200 : ℝ)*(log (cap X))^2/X)
      atTop (𝓝 0) := by
  have hsmall := ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 19/200)).comp_tendsto
    real_cap_top).tendsto_div_nhds_zero
  have hlim : Tendsto (fun X : ℕ => 10 * ((log (cap X))^2 /
      (cap X:ℝ)^(19/200:ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def,Real.rpow_two] using hsmall.const_mul 10
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (0:ℝ))
    tendsto_const_nhds hlim
  · filter_upwards with X
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with X hx
    have hp : (0:ℝ) < X := by exact_mod_cast hx
    have hc : (0:ℝ) < cap X := by unfold cap; positivity
    have hcap : (cap X:ℝ) ≤ 5*X := by exact_mod_cast (show cap X ≤ 5*X by unfold cap; omega)
    have hr := rpow_pos_of_pos hc (19/200:ℝ)
    have he : (cap X:ℝ)^(181/200:ℝ) * (cap X:ℝ)^(19/200:ℝ) = cap X := by
      rw [← rpow_add hc,show (181/200:ℝ)+19/200 = 1 by norm_num,rpow_one]
    rw [mul_div_assoc',div_le_div_iff₀ hp hr]
    nlinarith only [mul_le_mul_of_nonneg_right hcap (sq_nonneg (log (cap X))),
      congrArg (fun t : ℝ => t*(log (cap X))^2) he]

end SGDirectRosser

namespace SGDirectRosser

open SophieGermain Finset Filter Real Chen Chen.LinearSieve
open scoped Topology

noncomputable def directDyadicScale (X : ℕ) : ℝ := X/(log (cap X))^2
noncomputable def directDensity (Q : ℕ) : ℝ :=
  (2*exp (-eulerMascheroniConstant)*chenConst Q / (19/200)) / Q.totient

theorem directDensity_pos (Q : ℕ) (hQ : 0 < Q) : 0 < directDensity Q := by
  unfold directDensity
  have hc : 0 < chenConst Q := twinConst_pos.trans_le (twinConst_le_chenConst Q)
  have ht : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  positivity

/-- A signed polynomial lower envelope on the actual cutoff gives an
asymptotic estimate for the original unweighted, squarefree dyadic count. -/
theorem dyadic_lower_of_polynomial (Q c : ℕ) (hQ : 0 < Q) (he : 2 ∣ Q)
    (hc : c.Coprime Q) (hcl : c < Q) (hadm : (2*c+1).Coprime Q)
    (s k : ℝ) (hs : 0 < s) (hs' : s < 100/19)
    (hpoly : ∀ᶠ X : ℕ in atTop, let z := roughCutoff X
      primeSieveProduct Q z * k ≤ rosserEval (directPrimes Q z) primeDensity (z+1) false
        (parameterLevel X s)) :
    Lower directDyadicScale (fun X => ((counts (dyad X) Q c).rough : ℝ)) (directDensity Q*k) := by
  obtain ⟨B,C,hB,hC,hbv⟩ := original_rough_lower_bv 4 (by norm_num)
  have heff := ((product_log_cap Q hQ.ne').div_const (Q.totient:ℝ)).mul_const k
  have hlim := (heff.sub (bv_error_zero C)).sub cleanup_error_zero
  have hlim' : Tendsto (fun X : ℕ =>
      primeSieveProduct Q (roughCutoff X)*log (cap X)/Q.totient*k -
      C*log (cap X)/(log X)^4 - 2*(cap X:ℝ)^(181/200:ℝ)*(log (cap X))^2/X)
      atTop (𝓝 (directDensity Q*k)) := by
    simpa only [sub_zero,directDensity] using hlim
  intro ε hε
  have hlow := hlim'.eventually (eventually_gt_nhds (sub_lt_self _ hε))
  have top : Tendsto (fun X : ℕ => (cap X:ℝ)^(19/200:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_atTop_mono (fun X => by exact_mod_cast (show X ≤ cap X by unfold cap; omega))
        tendsto_natCast_atTop_atTop)
  filter_upwards [hlow,hbv,hpoly,parameterLevel_bv Q hQ s B hs hs' hB.le,
    (parameterLevel_top s hs).eventually (eventually_gt_atTop 1), top.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (2:ℕ)] with X hw hwgt poly hD hL hlg hx
  have h := hwgt (dyad X) Q c ⌈parameterLevel X s⌉₊ hQ he hc hcl hadm hlg hD
    (parameterLevel X s) hL (Nat.le_ceil _)
  let V := primeSieveProduct Q (roughCutoff X)
  let ℓ := log (cap X:ℝ)
  let R : ℝ := (counts (dyad X) Q c).rough
  let E := 2*(cap X:ℝ)^(181/200:ℝ)
  have hx0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hφ : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hlx : 0 < log (X:ℝ) := log_pos (by exact_mod_cast (show 1 < X by omega))
  have hℓ : 0 < ℓ := log_pos (by exact_mod_cast (show 1 < cap X by unfold cap; omega))
  have hlog : log ((2*X:ℕ):ℝ) ≤ ℓ :=
    log_le_log (by positivity) (by exact_mod_cast (show 2*X ≤ cap X by unfold cap; omega))
  have hcR : 0 ≤ R + E := by dsimp only [R,E]; positivity
  have hwidth : 2*X-X = X := by omega
  simp only [dyad,hwidth] at h
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast] at h
  have hm : ((X:ℝ)/Q.totient)*(V*k) - C*X/(log X)^4 ≤ ℓ*(R+E) :=
    (sub_le_sub_right (mul_le_mul_of_nonneg_left poly (div_nonneg hx0.le hφ.le)) _).trans
      (h.trans (mul_le_mul_of_nonneg_right hlog hcR))
  have hnorm : V*ℓ/Q.totient*k - C*ℓ/(log X)^4 - E*ℓ^2/X ≤ R*ℓ^2/X := by
    calc
      _ = (((X:ℝ)/Q.totient)*(V*k) - C*X/(log X)^4)*ℓ/X - E*ℓ^2/X := by field_simp
      _ ≤ (ℓ*(R+E))*ℓ/X - E*ℓ^2/X := by gcongr
      _ = _ := by ring
  change directDensity Q*k-ε < V*ℓ/Q.totient*k - C*ℓ/(log X)^4 - E*ℓ^2/X at hw
  change (directDensity Q*k-ε)*((X:ℝ)/ℓ^2) ≤ R
  calc
    _ ≤ (R*ℓ^2/X)*((X:ℝ)/ℓ^2) := by gcongr; exact hw.le.trans hnorm
    _ = R := by field_simp

end SGDirectRosser

namespace SGDirectRosser

open SophieGermain Finset Filter Real Chen Chen.LinearSieve
open scoped Topology

theorem dyadic_lower_of_compact_at {Q c : ℕ} (hQ : 0 < Q) (he : 2 ∣ Q)
    (hc : c.Coprime Q) (hcl : c < Q) (hadm : (2*c+1).Coprime Q)
    {s : ℝ} (hs : 2 < s) (hs' : s < 100/19)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ z : ℕ, 2 ≤ z →
      s ≤ sieveParameter L (z+1) → sieveParameter L (z+1) ≤ s →
      ∀ P : Finset ℕ, (∀ p ∈ P,p.Prime) → (∀ p ∈ P, 2 < p) →
      sieveProduct P primeDensity (z+1) *
        (lowerLinearSieveFunction (sieveParameter L (z+1))-ε) ≤ rosserEval P primeDensity (z+1) false L) :
    Lower directDyadicScale (fun X => ((counts (dyad X) Q c).rough : ℝ))
      (directDensity Q * lowerLinearSieveFunction s) := by
  intro ε hε
  let ρ := ε / (2*directDensity Q)
  have hd := directDensity_pos Q hQ
  have hρ : 0 < ρ := div_pos hε (by positivity)
  have hs0 : 0 < s := by linarith
  have happ : ∀ᶠ X : ℕ in atTop, let z := roughCutoff X
      primeSieveProduct Q z * (lowerLinearSieveFunction s-ρ) ≤
        rosserEval (directPrimes Q z) primeDensity (z+1) false (parameterLevel X s) := by
    filter_upwards [(parameterLevel_top s hs0).eventually (hp ρ hρ),
      cutoff_top.eventually (eventually_ge_atTop 2)] with X h hz
    have hpar := parameterLevel_exact (X:=X) (by omega : 1 ≤ roughCutoff X) s
    have hsieve := directPrimes_spec Q (roughCutoff X)
    have hh := h (roughCutoff X) hz hpar.ge hpar.le _ hsieve.1 hsieve.2.1
    rwa [hpar,direct_product] at hh
  have h := dyadic_lower_of_polynomial Q c hQ he hc hcl hadm s (lowerLinearSieveFunction s-ρ)
    hs0 hs' happ (ε/2) (half_pos hε)
  have heq : directDensity Q*(lowerLinearSieveFunction s-ρ)-ε/2 =
      directDensity Q*lowerLinearSieveFunction s-ε := by dsimp only [ρ]; field_simp; ring
  rwa [heq] at h

/-- Passage to the limiting exponent uses a sequence of fixed levels strictly
below 1/2. No assertion about a BV estimate at the endpoint is introduced. -/
theorem dyadic_endpoint_of_fixed {Q c : ℕ}
    (hfixed : ∀ s : ℝ, 2 < s → s < 100/19 →
      Lower directDyadicScale (fun X => ((counts (dyad X) Q c).rough : ℝ))
        (directDensity Q * lowerLinearSieveFunction s)) :
    Lower directDyadicScale (fun X => ((counts (dyad X) Q c).rough : ℝ))
      (directDensity Q * lowerLinearSieveFunction (100/19)) := by
  let a (n : ℕ) : ℝ := 100/19 - 1/((n:ℝ)+1)
  have h1 : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => by
      change (n:ℝ) ≤ (n:ℝ)+1; linarith) tendsto_natCast_atTop_atTop)
  have ha : Tendsto a atTop (𝓝 (100/19)) := by simpa [a] using tendsto_const_nhds.sub h1
  have hcont : ContinuousAt lowerLinearSieveFunction (100/19) :=
    (continuousOn_lowerLinearSieveFunction.continuousAt (Ici_mem_nhds (by norm_num)))
  have ht := (hcont.tendsto.comp ha).const_mul (directDensity Q)
  intro ε hε
  obtain ⟨n,hn⟩ := (ht.eventually (eventually_gt_nhds
    (sub_lt_self _ (half_pos hε)))).exists
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hlu : 1/((n:ℝ)+1) ≤ 1 := (div_le_one hp).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hs : 2 < a n := by dsimp [a]; linarith
  have hs' : a n < 100/19 := sub_lt_self _ (by positivity)
  filter_upwards [hfixed (a n) hs hs' (ε/2) (half_pos hε)] with X hX
  apply le_trans (mul_le_mul_of_nonneg_right _ (show 0 ≤ directDyadicScale X by
    unfold directDyadicScale; positivity)) hX
  change _ < directDensity Q * lowerLinearSieveFunction (a n) at hn
  linarith

end SGDirectRosser

namespace SGDirectRosser

open SophieGermain Set MeasureTheory Real Chen Chen.LinearSieve

private theorem second_derivative (t : ℝ) (ht : 3 ≤ t) :
    HasDerivAt sieveSecondIntegral (log (t-1-1)/(t-1)) t := by
  have hi : IntervalIntegrable (fun v : ℝ => log (v-1)/v) volume 2 (t-1) :=
    (continuousOn_sieveSecondKernel.mono (by intro v hv; change 1 < v; linarith [hv.1])).intervalIntegrable_of_Icc
      (by linarith)
  have hmem : t-1 ∈ Ioi (1:ℝ) := by change 1 < t-1; linarith
  have hm := continuousOn_sieveSecondKernel.stronglyMeasurableAtFilter (μ:=volume) isOpen_Ioi (t-1) hmem
  have hc := continuousOn_sieveSecondKernel.continuousAt (isOpen_Ioi.mem_nhds hmem)
  have h := (intervalIntegral.integral_hasDerivAt_right hi hm hc).comp t ((hasDerivAt_id t).sub_const 1)
  unfold sieveSecondIntegral
  simpa [Function.comp_def] using h

/-- Integration by parts identifies the calibrated second-interval correction
with the single integral already bounded by the main quadrature certificate. -/
theorem lower_second_integral :
    (∫ t in (3:ℝ)..(81/19), (1/t)*sieveSecondIntegral t) =
      ∫ u in (2:ℝ)..(62/19), log (u-1)/u * log ((81/19)/(1+u)) := by
  let b : ℝ := 81/19
  let f (t : ℝ) := log (t-1-1)/(t-1)
  let g (t : ℝ) := log b - log t
  let g' (t : ℝ) := -(1/t)
  have hab : 3 ≤ b := by norm_num [b]
  have ii : uIcc (3:ℝ) b = Icc 3 b := uIcc_of_le hab
  have d₁ : ∀ t ∈ uIcc (3:ℝ) b, HasDerivAt sieveSecondIntegral (f t) t :=
    fun t ht => second_derivative t ((ii ▸ ht : t ∈ Icc 3 b).1)
  have d₂ : ∀ t ∈ uIcc (3:ℝ) b, HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [(ii ▸ ht : t ∈ Icc 3 b).1]
    simpa [g,g',one_div] using (Real.hasDerivAt_log ht0).const_sub (log b)
  have i₁ : IntervalIntegrable f volume 3 b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    have h₁ : t-1 ≠ 0 := by linarith [ht.1]
    have h₂ : t-1-1 ≠ 0 := by linarith [ht.1]
    unfold f
    fun_prop (disch := assumption)
  have i₂ : IntervalIntegrable g' volume 3 b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    have h₁ : t ≠ 0 := by linarith [ht.1]
    unfold g'
    fun_prop (disch := assumption)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul d₁ d₂ i₁ i₂
  have f3 : sieveSecondIntegral 3 = 0 := by norm_num [sieveSecondIntegral]
  have gb : g b = 0 := sub_self _
  rw [gb,f3,mul_zero,zero_mul,sub_zero,zero_sub] at h
  have hn : (∫ t in (3:ℝ)..b, sieveSecondIntegral t*g' t) =
      -(∫ t in (3:ℝ)..b, (1/t)*sieveSecondIntegral t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [g']
    ring
  rw [hn,neg_inj] at h
  let k (u : ℝ) := log (u-1)/u*log (b/(1+u))
  have he : (∫ t in (3:ℝ)..b, f t*g t) = ∫ t in (3:ℝ)..b, k (t-1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : t ≠ 0 := by linarith [(ii ▸ ht : t ∈ Icc 3 b).1]
    dsimp only [k,f,g]
    rw [show 1+(t-1) = t by ring,log_div (by norm_num [b]) ht0]
  rw [he,intervalIntegral.integral_comp_sub_right k 1] at h
  simpa only [show (3:ℝ)-1=2 by norm_num,show b-1=62/19 by norm_num [b]] using h

theorem endpoint_certificate (Q : ℕ) (hQ : 0 < Q) :
    (8*chenConst Q/Q.totient) * (1476189112571581/10^15 : ℝ) ≤
      directDensity Q * lowerLinearSieveFunction (100/19) := by
  have hc : 0 < chenConst Q := twinConst_pos.trans_le (twinConst_le_chenConst Q)
  have hφ : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hh := mul_le_mul_of_nonneg_left SieveQuadrature.lowerDelayOriginal
    (show 0 ≤ 8*chenConst Q/Q.totient by positivity)
  rw [lowerLinearSieveFunction_second_calibrated _ (by norm_num) (by norm_num),
    show (100/19:ℝ)-1=81/19 by norm_num,lower_second_integral,directDensity,exp_neg]
  apply hh.trans_eq
  field_simp
  ring

end SGDirectRosser

namespace SGDirectRosser

open SophieGermain Finset Filter Real Chen Chen.LinearSieve

theorem scale_dyad_eq (Q X : ℕ) (hQ : 0 < Q) :
    scale (dyad X) Q = (2 * (chenConst Q/Q.totient)) * directDyadicScale X := by
  have hwidth : 2*X-X=X := by omega
  unfold scale directDyadicScale
  simp only [dyad,hwidth]
  rw [chenConst_div_totient_eq Q hQ]
  ring

theorem original_rough_certificate_of_endpoint {Q c : ℕ} (hQ : 0 < Q)
    (hend : Lower directDyadicScale (fun X => ((counts (dyad X) Q c).rough : ℝ))
      (directDensity Q * lowerLinearSieveFunction (100/19))) :
    Lower (fun X => scale (dyad X) Q) (fun X => ((counts (dyad X) Q c).rough : ℝ)) sieveBase := by
  let K := 2*(chenConst Q/Q.totient)
  have hc : 0 < chenConst Q := twinConst_pos.trans_le (twinConst_le_chenConst Q)
  have hφ : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hK : 0 < K := by dsimp [K]; positivity
  have hh := hend.weaken (endpoint_certificate Q hQ) (fun X => by unfold directDyadicScale; positivity)
  intro ε hε
  filter_upwards [hh (ε*K) (mul_pos hε hK)] with X hX
  rw [scale_dyad_eq Q X hQ]
  change (sieveBase-ε)*(K*directDyadicScale X) ≤ _
  have heq : (sieveBase-ε)*(K*directDyadicScale X) =
      ((8*chenConst Q/Q.totient)*(1476189112571581/10^15:ℝ)-ε*K)*directDyadicScale X := by
    unfold sieveBase K
    ring
  rwa [heq]

end SGDirectRosser

namespace SGDirectRosser

open SophieGermain Filter Real Chen.LinearSieve

/-- At every fixed positive linear-sieve parameter strictly between 2 and the
limiting parameter, the lower profile applies to the actual squarefree dyadic rows. -/
theorem original_rough_at_parameter {Q c : ℕ} (hQ : 0 < Q) (he : 2 ∣ Q)
    (hc : c.Coprime Q) (hcl : c < Q) (hadm : (2*c+1).Coprime Q)
    {s : ℝ} (hs : 2 < s) (hs' : s < 100/19) :
    Lower directDyadicScale (fun X => ((counts (dyad X) Q c).rough : ℝ))
      (directDensity Q * lowerLinearSieveFunction s) :=
  dyadic_lower_of_compact_at hQ he hc hcl hadm hs hs'
    (fun ε hε => eventually_rosser_lower_polynomial_compact s s ε hs le_rfl hε)

/-- The optimal limiting parameter is accessible in the lower-limit
inequality by continuity from admissible fixed levels. -/
theorem original_rough_endpoint {Q c : ℕ} (hQ : 0 < Q) (he : 2 ∣ Q)
    (hc : c.Coprime Q) (hcl : c < Q) (hadm : (2*c+1).Coprime Q) :
    Lower directDyadicScale (fun X => ((counts (dyad X) Q c).rough : ℝ))
      (directDensity Q * lowerLinearSieveFunction (100/19)) :=
  dyadic_endpoint_of_fixed (fun _ hs hs' => original_rough_at_parameter hQ he hc hcl hadm hs hs')

/-- The project's certified numerical rough lower bound on every full dyad,
for each fixed even modulus and admissible reduced class, is unconditional. -/
theorem original_rough_dyadic_lower {Q c : ℕ} (hQ : 0 < Q) (he : 2 ∣ Q)
    (hc : c.Coprime Q) (hcl : c < Q) (hadm : (2*c+1).Coprime Q) :
    Lower (fun X => scale (dyad X) Q) (fun X => ((counts (dyad X) Q c).rough : ℝ)) sieveBase :=
  original_rough_certificate_of_endpoint hQ (original_rough_endpoint hQ he hc hcl hadm)

theorem original_rough_eleven_mod_twelve :
    Lower (fun X => scale (dyad X) 12) (fun X => ((counts (dyad X) 12 11).rough : ℝ))
      sieveBase :=
  original_rough_dyadic_lower (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The original dyadic W theorem now has exactly three outstanding upper estimates. -/
theorem original_W_lower_of_three_uppers {Q c : ℕ} (hQ : 0 < Q) (he : 2 ∣ Q)
    (hc : c.Coprime Q) (hcl : c < Q) (hadm : (2*c+1).Coprime Q)
    (hmarked : Upper (fun X => scale (dyad X) Q)
      (fun X => ((counts (dyad X) Q c).marked : ℝ)/2) markedLoss)
    (hone : Upper (fun X => scale (dyad X) Q)
      (fun X => ((counts (dyad X) Q c).tripleOne : ℝ)/2) oneLoss)
    (hzero : Upper (fun X => scale (dyad X) Q)
      (fun X => ((counts (dyad X) Q c).tripleZero : ℝ)) zeroLoss) :
    Lower (fun X => scale (dyad X) Q) (fun X => (counts (dyad X) Q c).W) lowerCoeff :=
  lower_from_sieve dyad Q c (original_rough_dyadic_lower hQ he hc hcl hadm) hmarked hone hzero

end SGDirectRosser

#print axioms Chen.LinearSieve.eventually_rosser_lower_polynomial_compact
#print axioms SGDirectRosser.original_rough_at_parameter
#print axioms SGDirectRosser.original_rough_endpoint
#print axioms SGDirectRosser.original_rough_dyadic_lower
#print axioms SGDirectRosser.original_rough_eleven_mod_twelve
#print axioms SGDirectRosser.original_W_lower_of_three_uppers

namespace SGDirectRosser

open SophieGermain Finset Filter Real Chen Chen.LinearSieve
open scoped Topology

noncomputable def directWindowScale {X : ℕ} (v : Window X) : ℝ :=
  ((v.hi-v.lo : ℕ) : ℝ) / (log (cap X))^2

private theorem polylog_cleanup_zero (c : ℝ) (hc : 0 < c) (j : ℕ) :
    Tendsto (fun X : ℕ => 2*(cap X:ℝ)^(181/200:ℝ)*(log (cap X))^(j+2)/(c*X))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun X : ℕ => (cap X:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun X => by exact_mod_cast (show X ≤ cap X by unfold cap; omega))
      tendsto_natCast_atTop_atTop
  have hsmall := ((isLittleO_log_rpow_rpow_atTop ((j+2 : ℕ) : ℝ) (by norm_num : (0:ℝ) < 19/200)).comp_tendsto ht).tendsto_div_nhds_zero
  change Tendsto (fun X : ℕ => (log (cap X))^((j+2 : ℕ) : ℝ)/(cap X:ℝ)^(19/200:ℝ)) atTop (𝓝 0) at hsmall
  simp only [rpow_natCast] at hsmall
  have hlim : Tendsto (fun X : ℕ => (10/c) * ((log (cap X))^(j+2)/(cap X:ℝ)^(19/200:ℝ)))
      atTop (𝓝 0) := by simpa using hsmall.const_mul (10/c)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (0:ℝ)) tendsto_const_nhds hlim
  all_goals filter_upwards [eventually_ge_atTop (2:ℕ)] with X hx
  · have hlog : 0 ≤ log (cap X:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ cap X by unfold cap; omega))
    positivity
  · have hp : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
    have hcap : (cap X:ℝ) ≤ 5*X := by exact_mod_cast (show cap X ≤ 5*X by unfold cap; omega)
    have hcp : (0:ℝ) < cap X := by unfold cap; positivity
    have hlog : 0 ≤ log (cap X:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ cap X by unfold cap; omega))
    have hr := rpow_pos_of_pos hcp (19/200:ℝ)
    have he : (cap X:ℝ)^(181/200:ℝ) * (cap X:ℝ)^(19/200:ℝ) = cap X := by
      rw [← rpow_add hcp,show (181/200:ℝ)+19/200 = 1 by norm_num,rpow_one]
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hc hp) (mul_pos hc hr)]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcap
      (pow_nonneg hlog (j+2))) hc.le, congrArg (fun t : ℝ => t*(log (cap X))^(j+2)*c) he]

/-- Every inverse-log window absorbs the uniform BV and squarefree errors after normalization. -/
theorem window_lower_of_polynomial (v : (X : ℕ) → Window X) (j : ℕ) (hv : InverseLogWindows v j)
    (Q c : ℕ) (hQ : 0 < Q) (he : 2 ∣ Q) (hc : c.Coprime Q) (hcl : c < Q)
    (hadm : (2*c+1).Coprime Q) (s k : ℝ) (hs : 0 < s) (hs' : s < 100/19)
    (hpoly : ∀ᶠ X : ℕ in atTop, let z := roughCutoff X
      primeSieveProduct Q z * k ≤ rosserEval (directPrimes Q z) primeDensity (z+1) false
        (parameterLevel X s)) :
    Lower (fun X => directWindowScale (v X)) (fun X => ((counts (v X) Q c).rough : ℝ)) (directDensity Q*k) := by
  obtain ⟨d,_,hd,_,hwin⟩ := hv
  obtain ⟨B,C,hB,hC,hbv⟩ := original_rough_lower_bv (j+4 : ℕ) (by positivity)
  have heff := ((product_log_cap Q hQ.ne').div_const (Q.totient:ℝ)).mul_const k
  have hlim := (heff.sub (bv_error_zero (C/d))).sub (polylog_cleanup_zero d hd j)
  have hlim' : Tendsto (fun X : ℕ =>
      primeSieveProduct Q (roughCutoff X)*log (cap X)/Q.totient*k -
      (C/d)*log (cap X)/(log X)^4 - 2*(cap X:ℝ)^(181/200:ℝ)*(log (cap X))^(j+2)/(d*X))
      atTop (𝓝 (directDensity Q*k)) := by simpa only [sub_zero,directDensity] using hlim
  intro ε hε
  have hlow := hlim'.eventually (eventually_gt_nhds (sub_lt_self _ hε))
  have top : Tendsto (fun X : ℕ => (cap X:ℝ)^(19/200:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_atTop_mono (fun X => by exact_mod_cast (show X ≤ cap X by unfold cap; omega))
        tendsto_natCast_atTop_atTop)
  filter_upwards [hlow,hbv,hpoly,parameterLevel_bv Q hQ s B hs hs' hB.le,
    (parameterLevel_top s hs).eventually (eventually_gt_atTop 1), top.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (2:ℕ), hwin] with X hw hwgt poly hD hL hlg hx hvX
  have h := hwgt (v X) Q c ⌈parameterLevel X s⌉₊ hQ he hc hcl hadm hlg hD
    (parameterLevel X s) hL (Nat.le_ceil _)
  let V := primeSieveProduct Q (roughCutoff X)
  let ℓ := log (cap X:ℝ)
  let W : ℝ := ((v X).hi-(v X).lo : ℕ)
  let R : ℝ := (counts (v X) Q c).rough
  let E := 2*(cap X:ℝ)^(181/200:ℝ)
  have hx0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hφ : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hlx : 0 < log (X:ℝ) := log_pos (by exact_mod_cast (show 1 < X by omega))
  have hℓ : 0 < ℓ := log_pos (by exact_mod_cast (show 1 < cap X by unfold cap; omega))
  have wid : d*(X:ℝ)/(log X)^j ≤ W := hvX.1
  have hw0 : 0 < W := lt_of_lt_of_le (by positivity) wid
  have hwrec : 1/W ≤ (log (X:ℝ))^j/(d*X) := by
    rw [div_le_div_iff₀ hw0 (mul_pos hd hx0),one_mul,mul_comm _ W]
    exact (div_le_iff₀ (pow_pos hlx j)).mp wid
  have hCAP : X ≤ cap X := by unfold cap; omega
  have hxℓ : log (X:ℝ) ≤ ℓ := log_le_log hx0 (by exact_mod_cast hCAP)
  have hlog : log ((v X).hi:ℝ) ≤ ℓ :=
    log_le_log (by exact_mod_cast (show 0 < (v X).hi from (by omega : 0 < X).trans_le ((v X).left.trans (v X).ordered)))
      (by exact_mod_cast ((v X).right.trans (show 2*X ≤ cap X by unfold cap; omega)))
  have hcR : 0 ≤ R + E := by dsimp only [R,E]; positivity
  rw [rpow_natCast] at h
  have hm : (W/Q.totient)*(V*k) - C*X/(log X)^(j+4) ≤ ℓ*(R+E) :=
    (sub_le_sub_right (mul_le_mul_of_nonneg_left poly (div_nonneg hw0.le hφ.le)) _).trans
      (h.trans (mul_le_mul_of_nonneg_right hlog hcR))
  have hnorm : V*ℓ/Q.totient*k - C*X/(log X)^(j+4)*ℓ/W - E*ℓ^2/W ≤ R*ℓ^2/W := by
    calc
      _ = ((W/Q.totient)*(V*k) - C*X/(log X)^(j+4))*ℓ/W - E*ℓ^2/W := by field_simp
      _ ≤ (ℓ*(R+E))*ℓ/W - E*ℓ^2/W := by gcongr
      _ = _ := by ring
  have hbvc : C*X/(log X)^(j+4)*ℓ/W ≤ (C/d)*ℓ/(log X)^4 := by
    calc
      _ = (C*X/(log X)^(j+4)*ℓ)*(1/W) := by ring
      _ ≤ (C*X/(log X)^(j+4)*ℓ)*((log X)^j/(d*X)) := by gcongr
      _ = _ := by rw [pow_add]; field_simp
  have hcln : E*ℓ^2/W ≤ E*ℓ^(j+2)/(d*X) := by
    have hp : (log (X:ℝ))^j ≤ ℓ^j := pow_le_pow_left₀ hlx.le hxℓ j
    calc
      _ = (E*ℓ^2)*(1/W) := by ring
      _ ≤ (E*ℓ^2)*((log X)^j/(d*X)) := by gcongr
      _ ≤ (E*ℓ^2)*(ℓ^j/(d*X)) := by gcongr
      _ = _ := by rw [pow_add]; ring
  change directDensity Q*k-ε < V*ℓ/Q.totient*k - (C/d)*ℓ/(log X)^4 - E*ℓ^(j+2)/(d*X) at hw
  change (directDensity Q*k-ε)*(W/ℓ^2) ≤ R
  have hcoef : directDensity Q*k-ε ≤ R*ℓ^2/W := by linarith only [hw,hnorm,hbvc,hcln]
  calc
    _ ≤ (R*ℓ^2/W)*(W/ℓ^2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = R := by field_simp

theorem original_window_rough_at_parameter (v : (X : ℕ) → Window X) (j : ℕ)
    (hv : InverseLogWindows v j) {Q c : ℕ} (hQ : 0 < Q) (he : 2 ∣ Q)
    (hc : c.Coprime Q) (hcl : c < Q) (hadm : (2*c+1).Coprime Q)
    {s : ℝ} (hs : 2 < s) (hs' : s < 100/19) :
    Lower (fun X => directWindowScale (v X)) (fun X => ((counts (v X) Q c).rough : ℝ))
      (directDensity Q * lowerLinearSieveFunction s) := by
  intro ε hε
  let ρ := ε / (2*directDensity Q)
  have hd := directDensity_pos Q hQ
  have hρ : 0 < ρ := div_pos hε (by positivity)
  have hs0 : 0 < s := by linarith
  have happ : ∀ᶠ X : ℕ in atTop, let z := roughCutoff X
      primeSieveProduct Q z * (lowerLinearSieveFunction s-ρ) ≤
        rosserEval (directPrimes Q z) primeDensity (z+1) false (parameterLevel X s) := by
    have hp := eventually_rosser_lower_polynomial_compact s s ρ hs le_rfl hρ
    filter_upwards [(parameterLevel_top s hs0).eventually hp,
      cutoff_top.eventually (eventually_ge_atTop 2)] with X h hz
    have hpar := parameterLevel_exact (X:=X) (by omega : 1 ≤ roughCutoff X) s
    have hsieve := directPrimes_spec Q (roughCutoff X)
    have hh := h (roughCutoff X) hz hpar.ge hpar.le _ hsieve.1 hsieve.2.1
    rwa [hpar,direct_product] at hh
  have h := window_lower_of_polynomial v j hv Q c hQ he hc hcl hadm s (lowerLinearSieveFunction s-ρ)
    hs0 hs' happ (ε/2) (half_pos hε)
  have heq : directDensity Q*(lowerLinearSieveFunction s-ρ)-ε/2 =
      directDensity Q*lowerLinearSieveFunction s-ε := by dsimp only [ρ]; field_simp; ring
  rwa [heq] at h

theorem original_window_rough_endpoint (v : (X : ℕ) → Window X) (j : ℕ)
    (hv : InverseLogWindows v j) {Q c : ℕ} (hQ : 0 < Q) (he : 2 ∣ Q)
    (hc : c.Coprime Q) (hcl : c < Q) (hadm : (2*c+1).Coprime Q) :
    Lower (fun X => directWindowScale (v X)) (fun X => ((counts (v X) Q c).rough : ℝ))
      (directDensity Q * lowerLinearSieveFunction (100/19)) := by
  let a (n : ℕ) : ℝ := 100/19 - 1/((n:ℝ)+1)
  have h1 : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => by
      change (n:ℝ) ≤ (n:ℝ)+1; linarith) tendsto_natCast_atTop_atTop)
  have ha : Tendsto a atTop (𝓝 (100/19)) := by simpa [a] using tendsto_const_nhds.sub h1
  have hcont : ContinuousAt lowerLinearSieveFunction (100/19) :=
    continuousOn_lowerLinearSieveFunction.continuousAt (Ici_mem_nhds (by norm_num))
  have ht := (hcont.tendsto.comp ha).const_mul (directDensity Q)
  intro ε hε
  obtain ⟨n,hn⟩ := (ht.eventually (eventually_gt_nhds (sub_lt_self _ (half_pos hε)))).exists
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hlu : 1/((n:ℝ)+1) ≤ 1 := (div_le_one hp).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hs : 2 < a n := by dsimp [a]; linarith
  have hs' : a n < 100/19 := sub_lt_self _ (by positivity)
  filter_upwards [original_window_rough_at_parameter v j hv hQ he hc hcl hadm hs hs' (ε/2) (half_pos hε)] with X hX
  apply le_trans (mul_le_mul_of_nonneg_right _ (show 0 ≤ directWindowScale (v X) by
    unfold directWindowScale; positivity)) hX
  change _ < directDensity Q * lowerLinearSieveFunction (a n) at hn
  linarith

/-- The numeric rough lower bound for exactly the moving windows in the original target. -/
theorem original_rough_window_lower (v : (X : ℕ) → Window X) (j : ℕ)
    (hv : InverseLogWindows v j) {Q c : ℕ} (hQ : 0 < Q) (he : 2 ∣ Q)
    (hc : c.Coprime Q) (hcl : c < Q) (hadm : (2*c+1).Coprime Q) :
    Lower (fun X => scale (v X) Q) (fun X => ((counts (v X) Q c).rough : ℝ)) sieveBase := by
  let K := 2*(chenConst Q/Q.totient)
  have hc' : 0 < chenConst Q := twinConst_pos.trans_le (twinConst_le_chenConst Q)
  have hφ : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hK : 0 < K := by dsimp [K]; positivity
  have hh := (original_window_rough_endpoint v j hv hQ he hc hcl hadm).weaken
    (endpoint_certificate Q hQ) (fun X => by unfold directWindowScale; positivity)
  intro ε hε
  filter_upwards [hh (ε*K) (mul_pos hε hK)] with X hX
  have hscale : scale (v X) Q = K*directWindowScale (v X) := by
    unfold scale K directWindowScale
    rw [chenConst_div_totient_eq Q hQ]
    ring
  rw [hscale]
  have heq : (sieveBase-ε)*(K*directWindowScale (v X)) =
      ((8*chenConst Q/Q.totient)*(1476189112571581/10^15:ℝ)-ε*K)*directWindowScale (v X) := by
    unfold sieveBase K
    ring
  rwa [heq]

theorem original_window_W_lower_of_three_uppers (v : (X : ℕ) → Window X) (j : ℕ)
    (hv : InverseLogWindows v j) {Q c : ℕ} (hQ : 0 < Q) (he : 2 ∣ Q)
    (hc : c.Coprime Q) (hcl : c < Q) (hadm : (2*c+1).Coprime Q)
    (hmarked : Upper (fun X => scale (v X) Q) (fun X => ((counts (v X) Q c).marked : ℝ)/2) markedLoss)
    (hone : Upper (fun X => scale (v X) Q) (fun X => ((counts (v X) Q c).tripleOne : ℝ)/2) oneLoss)
    (hzero : Upper (fun X => scale (v X) Q) (fun X => ((counts (v X) Q c).tripleZero : ℝ)) zeroLoss) :
    Lower (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).W) lowerCoeff :=
  lower_from_sieve v Q c (original_rough_window_lower v j hv hQ he hc hcl hadm) hmarked hone hzero

end SGDirectRosser

#print axioms SGDirectRosser.original_window_rough_at_parameter
#print axioms SGDirectRosser.original_window_rough_endpoint
#print axioms SGDirectRosser.original_rough_window_lower
#print axioms SGDirectRosser.original_window_W_lower_of_three_uppers

namespace SGDirectRosser

open Filter Finset Real SGDirectProgression Chen.LinearSieve

noncomputable def markedModel (lo hi Q c k : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P,p.Prime) (ho : ∀ p ∈ P,2<p) : BoundingSieve :=
  let S := model lo hi Q c P hp ho
  { S with weights := fun n => if k ∣ n then S.weights n else 0
           weights_nonneg := fun n => by split_ifs; exact S.weights_nonneg n; exact le_rfl
           totalMass := ((hi-lo : ℕ):ℝ)/Q.totient/k.totient }

noncomputable def markedMass (lo hi Q c k : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ p ∈ siftedRows lo hi Q c P, if k ∣ (2*p+1) then log p else 0

theorem marked_sifted (lo hi Q c k : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P,p.Prime) (ho : ∀ p ∈ P,2<p) :
    (markedModel lo hi Q c k P hp ho).siftedSum = markedMass lo hi Q c k P := by
  classical
  unfold markedMass siftedRows
  rw [sum_filter]
  change (∑ n ∈ (Ioc lo hi).image (fun p => 2*p+1),
    if (∏ r ∈ P,r).Coprime n then (if k ∣ n then weight Q c n else 0) else 0) = _
  rw [sum_image (by intro a _ b _ he; change 2*a+1=2*b+1 at he; omega)]
  apply sum_congr rfl
  intro p _
  have he : (2*p+1)/2=p := by omega
  simp only [weight,he]
  split_ifs <;> simp_all

theorem marked_rem (lo hi Q c k : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P,p.Prime) (ho : ∀ p ∈ P,2<p) (d : ℕ)
    (hdk : d.Coprime k) (hc : Q.Coprime (d*k)) :
    (markedModel lo hi Q c k P hp ho).rem d =
      directMass lo hi Q c (d*k) - ((hi-lo:ℕ):ℝ)/(Q*(d*k)).totient := by
  let S := model lo hi Q c P hp ho
  have hm : (markedModel lo hi Q c k P hp ho).multSum d = S.multSum (d*k) := by
    apply sum_congr rfl
    intro n _
    change (if d ∣ n then (if k ∣ n then S.weights n else 0) else 0) =
      if d*k ∣ n then S.weights n else 0
    have he : d*k ∣ n ↔ d ∣ n ∧ k ∣ n :=
      ⟨fun h => ⟨(dvd_mul_right d k).trans h,(dvd_mul_left k d).trans h⟩,
        fun h => hdk.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [he]
    split_ifs <;> simp_all
  rw [← actual_rem lo hi Q c P hp ho (d*k) hc,BoundingSieve.rem,BoundingSieve.rem,hm]
  change S.multSum (d*k)-primeDensity d*(_/Q.totient/k.totient) =
    S.multSum (d*k)-primeDensity (d*k)*(_/Q.totient)
  simp [Nat.totient_mul hdk,div_eq_mul_inv]
  ring

/-- Each combined divisor modulus appears at most once, since the marked prime
lies strictly above every small sieving prime. -/
theorem marked_finite_upper (lo hi Q c z D : ℕ) (P K : Finset ℕ)
    (hp : ∀ p ∈ P,p.Prime) (ho : ∀ p ∈ P,2<p) (hz : ∀ p ∈ P,p<z)
    (hk : ∀ k ∈ K,k.Prime) (hsep : ∀ p ∈ P,∀ k ∈ K,p<k)
    (hQP : Q.Coprime (∏ r ∈ P,r)) (hQK : ∀ k ∈ K,Q.Coprime k)
    (L : ℕ → ℝ) (hL : ∀ k ∈ K,1<L k) (hLD : ∀ k ∈ K,L k ≤ (D/k:ℕ)) :
    (∑ k ∈ K, markedMass lo hi Q c k P) ≤
      (∑ k ∈ K, (((hi-lo:ℕ):ℝ)/Q.totient/k.totient) * rosserEval P primeDensity z true (L k)) +
      ∑ m ∈ (Icc 1 D).filter (Nat.Coprime Q),
        |directMass lo hi Q c m - ((hi-lo:ℕ):ℝ)/(Q*m).totient| := by
  classical
  let E (m : ℕ) := if Q.Coprime m then |directMass lo hi Q c m - ((hi-lo:ℕ):ℝ)/(Q*m).totient| else 0
  have hE (m : ℕ) : 0 ≤ E m := by dsimp [E]; split_ifs <;> positivity
  have hone (k : ℕ) (hm : k ∈ K) :
      markedMass lo hi Q c k P ≤ (((hi-lo:ℕ):ℝ)/Q.totient/k.totient) *
        rosserEval P primeDensity z true (L k) +
        ∑ d ∈ (∏ p ∈ P,p).divisors with d*k ≤ D, E (d*k) := by
    let S := markedModel lo hi Q c k P hp ho
    have hkp : k.Coprime (∏ p ∈ P,p) := Nat.coprime_prod_right_iff.mpr (fun p h =>
      (hk k hm).coprime_iff_not_dvd.mpr (fun hd =>
        (Nat.le_of_dvd (hp p h).pos hd).not_gt (hsep p h k hm)))
    have h := (rosser_sieve_bounds_of_divisor_remainders S P hp rfl z hz (L k) (hL k hm) (D/k)
      (hLD k hm) (fun d => E (d*k)) (by
        intro d hd _
        have hdvd : d ∣ ∏ p ∈ P,p := (Nat.mem_divisors.mp hd).1
        have hdk := (hkp.of_dvd_right hdvd).symm
        have hQdk := (hQP.of_dvd_right hdvd).mul_right (hQK k hm)
        change |(markedModel lo hi Q c k P hp ho).rem d| ≤ E (d*k)
        rw [marked_rem lo hi Q c k P hp ho d hdk hQdk]
        dsimp only [E]
        split_ifs
        exact le_rfl)).2
    rw [show S.totalMass = ((hi-lo:ℕ):ℝ)/Q.totient/k.totient from rfl,
      show S.nu = primeDensity from rfl,show S.prodPrimes = ∏ p ∈ P,p from rfl] at h
    rw [← marked_sifted lo hi Q c k P hp ho]
    simpa only [Nat.le_div_iff_mul_le (hk k hm).pos] using h
  have hagg := sum_le_sum hone
  have htotal := sum_middlePrime_errors_le P K hp hk hsep D E hE
  have hsum : (∑ m ∈ Icc 1 D,E m) = ∑ m ∈ (Icc 1 D).filter (Nat.Coprime Q),
      |directMass lo hi Q c m - ((hi-lo:ℕ):ℝ)/(Q*m).totient| := by rw [sum_filter]
  rw [sum_add_distrib] at hagg
  exact hagg.trans (_root_.add_le_add le_rfl (htotal.trans_eq hsum))

theorem marked_upper_bv (A : ℝ) (hA : 0<A) :
    ∃ B C : ℝ, 0<B ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ Q c lo hi D z : ℕ,
      0<Q → 2 ∣ Q → c.Coprime Q → X≤lo → lo≤hi → hi≤2*X →
      (Q*D:ℕ) ≤ sqrt X/(log (2*X:ℕ))^B → ∀ P K : Finset ℕ,
      (∀ p ∈ P,p.Prime) → (∀ p ∈ P,2<p) → (∀ p ∈ P,p<z) →
      (∀ k ∈ K,k.Prime) → (∀ p ∈ P,∀ k ∈ K,p<k) → Q.Coprime (∏ r ∈ P,r) →
      (∀ k ∈ K,Q.Coprime k) → ∀ L : ℕ → ℝ, (∀ k ∈ K,1<L k) → (∀ k ∈ K,L k ≤ (D/k:ℕ)) →
      (∑ k ∈ K, markedMass lo hi Q c k P) ≤
        (∑ k ∈ K, (((hi-lo:ℕ):ℝ)/Q.totient/k.totient) * rosserEval P primeDensity z true (L k)) +
          C*X/(log X)^A := by
  obtain ⟨B,C,hB,hC,hbv⟩ := SGDirectDistribution.direct_mass_bv_uniform A hA
  refine ⟨B,C,hB,hC,?_⟩
  filter_upwards [hbv] with X hx
  intro Q c lo hi D z hQ he hc h1 h2 h3 hD P K hp ho hz hk hs hP hK L hL hLD
  exact (marked_finite_upper lo hi Q c z D P K hp ho hz hk hs hP hK L hL hLD).trans
    (_root_.add_le_add le_rfl (hx Q c lo hi D hQ he hc h1 h2 h3 hD))

end SGDirectRosser

#print axioms SGDirectRosser.marked_rem
#print axioms SGDirectRosser.marked_finite_upper
#print axioms SGDirectRosser.marked_upper_bv

namespace SGDirectRosser

open SophieGermain Finset Filter Real Chen.LinearSieve

/-- The original mark thresholds, with the rough endpoint retained exactly. -/
noncomputable def directMarks (X Q : ℕ) : Finset ℕ :=
  (cap X).primesLE.filter (fun k => roughCutoff X < k ∧ k^16 < (cap X)^5 ∧ ¬ k ∣ Q)

theorem directMarks_spec (X Q : ℕ) :
    (∀ k ∈ directMarks X Q,k.Prime) ∧
      (∀ p ∈ directPrimes Q (roughCutoff X), ∀ k ∈ directMarks X Q,p < k) ∧
      ∀ k ∈ directMarks X Q,Q.Coprime k := by
  have h (k : ℕ) (hk : k ∈ directMarks X Q) := Nat.mem_primesLE.mp (mem_filter.mp hk).1
  refine ⟨fun k hk => (h k hk).2,?_,?_⟩
  · intro p hp k hk
    exact (Nat.lt_succ_iff.mp ((directPrimes_spec Q _).2.2.1 p hp)).trans_lt (mem_filter.mp hk).2.1
  · intro k hk
    exact ((h k hk).2.coprime_iff_not_dvd.mpr (mem_filter.mp hk).2.2.2).symm

private theorem marked_row_coverage {X : ℕ} (v : Window X) (Q c : ℕ)
    (hc : c < Q) (hadm : (2*c+1).Coprime Q) {p : ℕ} (hp : p ∈ rows v Q c) :
    p ∈ siftedRows v.lo v.hi Q c (directPrimes Q (roughCutoff X)) ∧
    marks X p ≤ ((directMarks X Q).filter (fun k => k ∣ 2*p+1)).card := by
  classical
  obtain ⟨hI,hpr,hmod,hnd,hr⟩ := mem_filter.mp hp
  constructor
  · rw [direct_rows_eq_raw v Q c hc hadm]
    exact mem_filter.mpr ⟨hI,hpr,hmod,hr⟩
  · let ls := (factors p).filter (fun r => decide (r^16 < (cap X)^5))
    change ls.length ≤ _
    rw [← List.toFinset_card_of_nodup (show ls.Nodup from hnd.filter _)]
    apply card_le_card
    intro r hm
    obtain ⟨hrmem,hrlt⟩ := List.mem_filter.mp (List.mem_toFinset.mp hm)
    have hpos : 0 < companion p := by simp [companion]
    obtain ⟨hprime,hd⟩ := (Nat.mem_primeFactorsList hpos.ne').mp hrmem
    have hbig : roughCutoff X < r := lt_of_not_ge (fun h =>
      ((roughCutoff_spec X r).mp h).not_ge (hr r hrmem))
    have hu : companion p ≤ cap X := by
      have hv := (mem_Ioc.mp hI).2.trans v.right
      dsimp [companion,cap]; omega
    have he : p ≡ c [MOD Q] := by
      change p%Q=c%Q; rwa [Nat.mod_eq_of_lt hc]
    have hem : companion p ≡ 2*c+1 [MOD Q] := ((Nat.ModEq.refl 2).mul he).add (Nat.ModEq.refl 1)
    have hcop : (companion p).Coprime Q := by
      simpa only [Nat.coprime_iff_gcd_eq_one,hem.gcd_eq] using hadm
    have hnq : ¬r ∣ Q := hprime.coprime_iff_not_dvd.mp (hcop.of_dvd_left hd)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd hpos hd).trans hu,hprime⟩,hbig,of_decide_eq_true hrlt,hnq⟩,hd⟩

/-- After logarithmic unweighting, the marked incidences from the main file
are bounded by the sum of the actual marked subsequences. -/
theorem original_marked_mass {X : ℕ} (v : Window X) (Q c : ℕ)
    (hc : c < Q) (hadm : (2*c+1).Coprime Q) (hx : 0<X) :
    log v.lo*((counts v Q c).marked : ℝ) ≤
      ∑ k ∈ directMarks X Q, markedMass v.lo v.hi Q c k (directPrimes Q (roughCutoff X)) := by
  classical
  let P := directPrimes Q (roughCutoff X)
  let K := directMarks X Q
  let S := siftedRows v.lo v.hi Q c P
  let w (p:ℕ) := log p * ((K.filter (fun k => k ∣ 2*p+1)).card:ℝ)
  have he (p : ℕ) : w p = ∑ k ∈ K, (if k ∣ 2*p+1 then log p else 0) := by
    rw [← sum_filter]
    simp [w,mul_comm]
  have hsum : (∑ k ∈ K,markedMass v.lo v.hi Q c k P) = ∑ p ∈ S,w p := by
    unfold markedMass
    rw [sum_comm]
    exact sum_congr rfl (fun p _ => (he p).symm)
  change log v.lo * ((∑ p ∈ rows v Q c, marks X p : ℕ) : ℝ) ≤ ∑ k ∈ K,markedMass v.lo v.hi Q c k P
  rw [hsum,Nat.cast_sum,mul_sum]
  calc
    _ ≤ ∑ p ∈ rows v Q c,w p := by
      apply sum_le_sum
      intro p hp
      have hh := marked_row_coverage v Q c hc hadm hp
      have hlt := (mem_Ioc.mp (mem_filter.mp hp).1).1
      dsimp only [w]
      have hlo : 0 < v.lo := hx.trans_le v.left
      exact mul_le_mul (log_le_log (by exact_mod_cast hlo) (by exact_mod_cast hlt.le))
        (by exact_mod_cast hh.2) (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast (show 1 ≤ p by omega)))
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun p hp => (marked_row_coverage v Q c hc hadm hp).1
      · intro p hp _
        obtain ⟨_,hpr,_,_⟩ := mem_filter.mp hp
        exact mul_nonneg (log_nonneg (by exact_mod_cast hpr.one_le)) (Nat.cast_nonneg _)

theorem original_marked_upper_bv (A : ℝ) (hA : 0<A) :
    ∃ B C : ℝ, 0<B ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (v : Window X) (Q c D : ℕ), 0<Q → 2 ∣ Q → c.Coprime Q → c<Q →
      (2*c+1).Coprime Q → (Q*D:ℕ) ≤ sqrt X/(log (2*X:ℕ))^B →
      ∀ L : ℕ → ℝ, (∀ k ∈ directMarks X Q,1<L k) → (∀ k ∈ directMarks X Q,L k ≤ (D/k:ℕ)) →
      log v.lo*((counts v Q c).marked:ℝ) ≤
        (∑ k ∈ directMarks X Q, (((v.hi-v.lo:ℕ):ℝ)/Q.totient/k.totient) *
          rosserEval (directPrimes Q (roughCutoff X)) primeDensity (roughCutoff X+1) true (L k)) +
          C*X/(log X)^A := by
  obtain ⟨B,C,hB,hC,hbv⟩ := marked_upper_bv A hA
  refine ⟨B,C,hB,hC,?_⟩
  filter_upwards [hbv,eventually_ge_atTop (1:ℕ)] with X hx hx1
  intro v Q c D hQ he hc hcl had hD L hL hLD
  obtain ⟨hp,ho,hz,hcop⟩ := directPrimes_spec Q (roughCutoff X)
  obtain ⟨hk,hsep,hK⟩ := directMarks_spec X Q
  exact (original_marked_mass v Q c hcl had hx1).trans <| hx Q c v.lo v.hi D _ hQ he hc
    v.left v.ordered v.right hD _ _ hp ho hz hk hsep hcop hK L hL hLD

end SGDirectRosser

#print axioms SGDirectRosser.original_marked_mass
#print axioms SGDirectRosser.original_marked_upper_bv

namespace SGDirectRosser

open SophieGermain Finset Filter Real Chen.LinearSieve

/-- On any fixed compact upper-sieve parameter interval, the uniform polynomial
estimate can be used for all marked primes with one aggregate BV error. -/
theorem original_marked_upper_compact (A a b ε : ℝ) (hA : 0<A) (ha : 1<a)
    (hab : a≤b) (hε : 0<ε) :
    ∃ B C L₀ : ℝ, 0<B ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (v : Window X) (Q c D : ℕ), 0<Q → 2 ∣ Q → c.Coprime Q → c<Q →
      (2*c+1).Coprime Q → (Q*D:ℕ) ≤ sqrt X/(log (2*X:ℕ))^B →
      ∀ L : ℕ → ℝ, (∀ k ∈ directMarks X Q,1<L k) → (∀ k ∈ directMarks X Q,L k ≤ (D/k:ℕ)) →
      (∀ k ∈ directMarks X Q,L₀ ≤ L k) →
      (∀ k ∈ directMarks X Q,a ≤ sieveParameter (L k) (roughCutoff X+1)) →
      (∀ k ∈ directMarks X Q,sieveParameter (L k) (roughCutoff X+1) ≤ b) →
      log v.lo*((counts v Q c).marked:ℝ) ≤
        (∑ k ∈ directMarks X Q, (((v.hi-v.lo:ℕ):ℝ)/Q.totient/k.totient) *
          (primeSieveProduct Q (roughCutoff X) *
          (upperLinearSieveFunction (sieveParameter (L k) (roughCutoff X+1))+ε))) +
          C*X/(log X)^A := by
  obtain ⟨L₀,h₀⟩ := eventually_atTop.1 (eventually_rosser_upper_polynomial_compact a b ε ha hab hε)
  obtain ⟨B,C,hB,hC,hbv⟩ := original_marked_upper_bv A hA
  refine ⟨B,C,L₀,hB,hC,?_⟩
  filter_upwards [hbv,cutoff_top.eventually (eventually_ge_atTop 2)] with X hx hz
  intro v Q c D hQ he hc hcl had hD L hL hLD hL₀ h1 h2
  have h := hx v Q c D hQ he hc hcl had hD L hL hLD
  have hP := directPrimes_spec Q (roughCutoff X)
  apply h.trans (_root_.add_le_add (sum_le_sum ?_) le_rfl)
  intro k hk
  have hf := h₀ (L k) (hL₀ k hk) (roughCutoff X) hz (h1 k hk) (h2 k hk)
    (directPrimes Q (roughCutoff X)) hP.1 hP.2.1
  rw [direct_product] at hf
  exact mul_le_mul_of_nonneg_left hf (by positivity)

end SGDirectRosser

#print axioms SGDirectRosser.original_marked_upper_compact

namespace SGDirectRosser

open Set Real MeasureTheory Chen Chen.LinearSieve SophieGermain

/-- On its two relevant branches, the normalized upper sieve profile is the
factor already used in the marked-prime exponent integral. -/
theorem upper_profile_marked {s : ℝ} (hs : 1 < s) (h5 : s ≤ 5) :
    upperLinearSieveFunction s = 2 * exp eulerMascheroniConstant / s * SGMarkedChange.Fzero s := by
  by_cases h3 : s ≤ 3
  · rw [upperLinearSieveFunction_initial_calibrated s hs h3]
    simp [SGMarkedChange.Fzero, max_eq_left h3]
  · have h3' : 3 ≤ s := le_of_not_ge h3
    rw [upperLinearSieveFunction_second_calibrated s h3' h5]
    congr 1
    unfold SGMarkedChange.Fzero
    rw [max_eq_right h3']
    congr 1
    have he : (∫ u in (3:ℝ)..s, SGMarkedChange.density u) =
        ∫ u in (3:ℝ)..s, (fun t : ℝ => log (t-1)/t) (u-1) := by
      apply intervalIntegral.integral_congr
      intro u hu
      dsimp only [SGMarkedChange.density]
      rw [show u-1-1 = u-2 by ring]
    rw [he,intervalIntegral.integral_comp_sub_right (fun t : ℝ => log (t-1)/t) 1]
    norm_num [sieveSecondIntegral]

/-- The half-incidence coefficient in the calibrated sieve equals the
project's marked integral in the original exponent variable. -/
theorem marked_profile_integral (Q : ℕ) (hQ : 0 < Q) :
    directDensity Q / 2 * (∫ t in (19/200:ℝ)..(5/16),
      upperLinearSieveFunction ((1/2-t)/(19/200))/t) =
      (2*(chenConst Q/Q.totient)) * (4 * ∫ t in (19/200:ℝ)..(5/16),
        SGMarkedChange.Fzero ((1/2-t)/(19/200))/(4*t*(1/2-t))) := by
  rw [← mul_assoc,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by norm_num)] at ht
  have ht0 : 0 < t := by linarith [ht.1]
  have ht' : 0 < 1/2-t := by linarith [ht.2]
  have hφ : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  dsimp only
  rw [upper_profile_marked (s := (1/2-t)/(19/200)) (by linarith [ht.2]) (by linarith [ht.1]),directDensity,exp_neg]
  field_simp [ht0.ne',ht'.ne',hφ.ne']

theorem marked_profile_certificate (Q : ℕ) (hQ : 0 < Q) :
    directDensity Q / 2 * (∫ t in (19/200:ℝ)..(5/16),
      upperLinearSieveFunction ((1/2-t)/(19/200))/t) ≤
      (2*(chenConst Q/Q.totient))*markedLoss := by
  rw [marked_profile_integral Q hQ,SGMarkedChange.original_marked]
  have hc : 0 < chenConst Q := twinConst_pos.trans_le (twinConst_le_chenConst Q)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change 4*(log (135/19)/2 + ∫ y in (0:ℝ)..1,SieveMarkedIntegral.integrand y) ≤ _
  unfold markedLoss
  linarith only [SieveMarkedIntegral.markedCoefficientUpper]

/-- An upper bound for the full marked count on the direct dyadic scale
supplies the half-incidence hypothesis of the project's lower-bound theorem. -/
theorem original_marked_of_profile {Q : ℕ} (hQ : 0 < Q) (population : ℕ → ℝ)
    (h : Upper directDyadicScale population (directDensity Q *
      (∫ t in (19/200:ℝ)..(5/16), upperLinearSieveFunction ((1/2-t)/(19/200))/t))) :
    Upper (fun X => scale (dyad X) Q) (fun X => population X / 2) markedLoss := by
  let K := 2*(chenConst Q/Q.totient)
  let I := ∫ t in (19/200:ℝ)..(5/16), upperLinearSieveFunction ((1/2-t)/(19/200))/t
  have hc : 0 < chenConst Q := twinConst_pos.trans_le (twinConst_le_chenConst Q)
  have hφ : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hK : 0 < K := by dsimp [K]; positivity
  have bound : directDensity Q / 2 * I ≤ K*markedLoss := marked_profile_certificate Q hQ
  intro ε hε
  filter_upwards [h (2*ε*K) (by positivity)] with X hx
  rw [scale_dyad_eq Q X hQ]
  change population X / 2 ≤ (markedLoss + ε)*(K*directDyadicScale X)
  have hX : 0 ≤ directDyadicScale X := by unfold directDyadicScale; positivity
  change population X ≤ (directDensity Q * I + 2*ε*K)*directDyadicScale X at hx
  calc
    population X / 2 ≤ ((directDensity Q * I + 2*ε*K)*directDyadicScale X)/2 := by linarith
    _ = (directDensity Q / 2 * I + ε*K)*directDyadicScale X := by ring
    _ ≤ (K*markedLoss + ε*K)*directDyadicScale X := by gcongr
    _ = _ := by ring

end SGDirectRosser

#print axioms SGDirectRosser.upper_profile_marked
#print axioms SGDirectRosser.marked_profile_integral
#print axioms SGDirectRosser.marked_profile_certificate
#print axioms SGDirectRosser.original_marked_of_profile

namespace SGDirectRosser

open SophieGermain Finset Filter Real Chen Chen.LinearSieve
open scoped Topology

private theorem log_succ_ratio {z x : ℕ → ℕ} {a : ℝ} (hz : Tendsto z atTop atTop)
    (hx : Tendsto x atTop atTop) (h : Tendsto (fun n => log (z n)/log (x n)) atTop (𝓝 a)) :
    Tendsto (fun n => log ((z n:ℝ)+1)/log (x n)) atTop (𝓝 a) := by
  have ht := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hx
  have h0 : Tendsto (fun n => log 2/log (x n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h (by simpa using h0.add h)
  all_goals filter_upwards [hz.eventually (eventually_ge_atTop 1),hx.eventually (eventually_gt_atTop 1)] with n hzn hxn
  all_goals have hzp : (0:ℝ) < z n := by exact_mod_cast hzn
  all_goals have hxl := log_pos (by exact_mod_cast hxn : (1:ℝ) < x n)
  · exact div_le_div_of_nonneg_right (log_le_log hzp (by linarith)) hxl.le
  · change _ ≤ log 2/log (x n) + log (z n)/log (x n)
    rw [← add_div, ← log_mul (by norm_num) hzp.ne']
    apply div_le_div_of_nonneg_right _ hxl.le
    apply log_le_log (by positivity)
    have : (1:ℝ) ≤ z n := by exact_mod_cast hzn
    linarith

private noncomputable def genuineCut (X : ℕ) := powerSieveCutoff (1/6) X

/-- Prime inputs whose companion survives sifting by all primes up to the sixth root of X. -/
noncomputable def sixthRootRows {X : ℕ} (v : Window X) (Q c : ℕ) : Finset ℕ :=
  siftedRows v.lo v.hi Q c (directPrimes Q (powerSieveCutoff (1/6) X))

private theorem genuineCut_top : Tendsto genuineCut atTop atTop := powerSieveCutoff_tendsto _ (by norm_num)

private theorem genuine_parameter_limit (s : ℝ) :
    Tendsto (fun X => sieveParameter (parameterLevel X s) ((genuineCut X:ℝ)+1)) atTop
      (𝓝 ((19/200*s)/(1/6))) := by
  have hcap : Tendsto cap atTop atTop := tendsto_atTop_mono
    (fun X => (show X ≤ cap X by unfold cap; omega)) tendsto_id
  have hnum := ((log_succ_ratio cutoff_top hcap log_cutoff_ratio).mul log_cap_ratio).mul_const s
  have hden := log_succ_ratio genuineCut_top tendsto_id
    (log_powerSieveCutoff_div_log_tendsto (1/6) (by norm_num))
  have h := hnum.div hden (by norm_num)
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with X hx
  have hlog : log (X:ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1<X by omega))).ne'
  have hcaplog : log (cap X:ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < cap X by unfold cap; omega))).ne'
  change (log ((roughCutoff X:ℝ)+1)/log (cap X)*(log (cap X)/log X)*s)/
    (log ((genuineCut X:ℝ)+1)/log X) = log (((roughCutoff X:ℝ)+1)^s)/log ((genuineCut X:ℝ)+1)
  rw [log_rpow (by positivity)]
  field_simp

private theorem prime_count_le_sifted {X : ℕ} (v : Window X) (Q c : ℕ)
    (hadm : (2*c+1).Coprime Q) (hx : 2 ≤ X) :
    (counts v Q c).prime ≤ (siftedRows v.lo v.hi Q c (directPrimes Q (genuineCut X))).card := by
  rw [← SGSignWords.genuine_card]
  apply card_le_card
  intro p hp
  obtain ⟨hr,hcomp⟩ := mem_filter.mp hp
  obtain ⟨hi,hp,hm,_⟩ := mem_filter.mp hr
  obtain ⟨hl,hhi⟩ := mem_Ioc.mp hi
  apply (mem_direct_rows hadm).2
  have hmod : p ≡ c [MOD Q] := by
    change p%Q = c%Q
    rw [← hm, Nat.mod_mod]
  refine ⟨hl,hhi,hp,hmod,?_⟩
  intro r hprime hrz hdiv
  have heq : r = companion p := ((Nat.dvd_prime hcomp).mp hdiv).resolve_left hprime.ne_one
  have hcut : genuineCut X ≤ X := by
    apply Nat.floor_le_of_le
    calc (X:ℝ)^(1/6:ℝ) ≤ (X:ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
         _ = X := rpow_one _
  have hxp := v.left
  unfold companion at heq
  omega

private noncomputable def primeScaleConstant (Q : ℕ) := 2 * SophieGermain.twinConstant / admissibleClasses Q

private theorem primeScaleConstant_pos (Q : ℕ) (hQ : 0 < Q) : 0 < primeScaleConstant Q := by
  have h1 : 0 < chenConst Q := twinConst_pos.trans_le (twinConst_le_chenConst Q)
  have h2 : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have h := div_pos h1 h2
  rw [chenConst_div_totient_eq Q hQ] at h
  unfold primeScaleConstant
  rw [mul_div_assoc]
  positivity

private theorem upper_sixth_with_slack (v : (X : ℕ) → Window X) (j : ℕ) (hv : InverseLogWindows v j)
    (Q c : ℕ) (hQ : 0 < Q) (he : 2 ∣ Q) (hc : c.Coprime Q) 
    (s ρ : ℝ) (hs : 4 < s) (hs' : s < 100/19) (hρ : 0 < ρ) :
    Upper (fun X => directWindowScale (v X)) (fun X => ((sixthRootRows (v X) Q c).card : ℝ))
      ((primeScaleConstant Q*(exp (-eulerMascheroniConstant)/(1/6))) *
        (upperLinearSieveFunction ((19/200*s)/(1/6))+ρ)) := by
  obtain ⟨d,_,hd,_,hwin⟩ := hv
  obtain ⟨B,C,hB,hC,hbv⟩ := direct_count_bounds_bv (j+4 : ℕ) (by positivity)
  let t : ℝ := (19/200*s)/(1/6)
  have ht2 : 2 < t := by dsimp [t]; linarith
  have ht3 : t < 3 := by dsimp [t]; linarith
  let par (X : ℕ) := sieveParameter (parameterLevel X s) ((genuineCut X:ℝ)+1)
  have hpar : Tendsto par atTop (𝓝 t) := genuine_parameter_limit s
  have hF := (continuousOn_upperLinearSieveFunction.continuousAt (Ioi_mem_nhds (by linarith : 1 < t))).tendsto.comp hpar
  have hV : Tendsto (fun X : ℕ => primeSieveProduct Q (genuineCut X)*log X/Q.totient) atTop
      (𝓝 (primeScaleConstant Q*(exp (-eulerMascheroniConstant)/(1/6)))) := by
    simpa only [direct_product,primeScaleConstant,genuineCut] using direct_product_class_limit Q hQ (1/6) (by norm_num)
  have hzero : Tendsto (fun X : ℕ => (C/d)/(log X)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (α:=ℝ) (by decide : 3 ≠ 0)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have heff := (((hV.mul (hF.add_const ρ)).add hzero).mul (log_cap_ratio.pow 2))
  simp only [add_zero,one_pow,mul_one] at heff
  intro ε hε
  have hupper := heff.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε))
  have hs0 : 0 < s := by linarith
  have hip := eventually_rosser_upper_polynomial_compact 2 3 ρ (by norm_num) (by norm_num) hρ
  filter_upwards [hupper,hbv,hwin,hpar.eventually (eventually_gt_nhds ht2),hpar.eventually (eventually_lt_nhds ht3),
    (parameterLevel_top s hs0).eventually hip,parameterLevel_bv Q hQ s B hs0 hs' hB.le,
    (parameterLevel_top s hs0).eventually (eventually_gt_atTop 1), genuineCut_top.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (2:ℕ)] with X hu hb hw htlo hthi hp hD hL hz hx
  let W : ℝ := ((v X).hi-(v X).lo : ℕ)
  let R : ℝ := (sixthRootRows (v X) Q c).card
  let V := primeSieveProduct Q (genuineCut X)
  let F := upperLinearSieveFunction (par X)+ρ
  let ℓ := log (cap X:ℝ)
  let lx := log (X:ℝ)
  have hx0 : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have hlx : 0 < lx := log_pos (by exact_mod_cast (show 1<X by omega))
  have hℓ : 0 < ℓ := log_pos (by exact_mod_cast (show 1 < cap X by unfold cap; omega))
  have hφ : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have wid : d*(X:ℝ)/lx^j ≤ W := hw.1
  have hw0 : 0 < W := lt_of_lt_of_le (by positivity) wid
  have hwrec : 1/W ≤ lx^j/(d*X) := by
    rw [div_le_div_iff₀ hw0 (mul_pos hd hx0),one_mul,mul_comm _ W]
    exact (div_le_iff₀ (pow_pos hlx j)).mp wid
  have hpz := directPrimes_spec Q (genuineCut X)
  have hpoly := hp _ hz htlo.le hthi.le _ hpz.1 hpz.2.1
  rw [direct_product] at hpoly
  have h := (hb Q c (v X).lo (v X).hi ⌈parameterLevel X s⌉₊ (genuineCut X) hQ he hc (v X).left
    (v X).ordered (v X).right hD (parameterLevel X s) hL (Nat.le_ceil _)).2
  rw [rpow_natCast] at h
  have hlog : lx ≤ log ((v X).lo:ℝ) := log_le_log hx0 (by exact_mod_cast (v X).left)
  have hm : lx*R ≤ W/Q.totient*(V*F)+C*X/lx^(j+4) :=
    ((mul_le_mul_of_nonneg_right hlog (by positivity)).trans h).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hpoly (div_nonneg hw0.le hφ.le)) _)
  have herr : (C*X/lx^(j+4))*lx/W ≤ (C/d)/lx^3 := by
    calc
      _ = (C*X/lx^(j+4)*lx)*(1/W) := by ring
      _ ≤ (C*X/lx^(j+4)*lx)*(lx^j/(d*X)) := by gcongr
      _ = _ := by rw [pow_add]; field_simp
  have hnorm : R*lx^2/W ≤ V*lx/Q.totient*F+(C/d)/lx^3 := by
    calc
      _ = (lx*R)*lx/W := by ring
      _ ≤ (W/Q.totient*(V*F)+C*X/lx^(j+4))*lx/W := by gcongr
      _ = V*lx/Q.totient*F+(C*X/lx^(j+4))*lx/W := by field_simp
      _ ≤ _ := by linarith only [herr]
  let A := (primeScaleConstant Q*(exp (-eulerMascheroniConstant)/(1/6)))*(upperLinearSieveFunction t+ρ)
  change (V*lx/Q.totient*F+(C/d)/lx^3)*(ℓ/lx)^2 < A+ε at hu
  change R ≤ (A+ε)*(W/ℓ^2)
  have hfinal : R*ℓ^2/W ≤ A+ε := by
    calc
      _ = (R*lx^2/W)*(ℓ/lx)^2 := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)).trans hu.le
  calc
    _ = (R*ℓ^2/W)*(W/ℓ^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hfinal (by positivity)

/-- The one-dimensional upper sieve at the sixth-root cutoff gives four times
the Hardy–Littlewood progression scale as an upper bound for all its surviving prime inputs. -/
theorem original_sixth_root_window_upper (v : (X : ℕ) → Window X) (j : ℕ) (hv : InverseLogWindows v j)
    {Q c : ℕ} (hQ : 0 < Q) (he : 2 ∣ Q) (hc : c.Coprime Q)  :
    Upper (fun X => scale (v X) Q) (fun X => ((sixthRootRows (v X) Q c).card : ℝ)) 4 := by
  let K := primeScaleConstant Q
  have hK : 0 < K := primeScaleConstant_pos Q hQ
  let b (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let s (n : ℕ) : ℝ := 100/19-b n
  have hb : Tendsto b atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => by
      change (n:ℝ) ≤ (n:ℝ)+1; linarith) tendsto_natCast_atTop_atTop)
  have hs : Tendsto s atTop (𝓝 (100/19)) := by simpa [s] using tendsto_const_nhds.sub hb
  have ht := (hs.const_mul (19/200:ℝ)).div_const (1/6:ℝ)
  norm_num at ht
  have ht' : Tendsto (fun n => (19/200*s n)/(1/6)) atTop (𝓝 3) := by convert ht using 1
  have hF := (continuousOn_upperLinearSieveFunction.continuousAt (Ioi_mem_nhds (by norm_num : (1:ℝ)<3))).tendsto.comp ht'
  have hlim := (hF.add hb).const_mul (K*(exp (-eulerMascheroniConstant)/(1/6)))
  have heval : (K*(exp (-eulerMascheroniConstant)/(1/6)))*(upperLinearSieveFunction 3+0) = 4*K := by
    rw [upperLinearSieveFunction_initial_calibrated 3 (by norm_num) le_rfl, exp_neg]
    field_simp
    ring
  rw [heval] at hlim
  intro ε hε
  have hslack : 0 < ε*K/2 := by positivity
  obtain ⟨n,hn⟩ := (hlim.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hslack))).exists
  have hbn : 0 < b n := by dsimp [b]; positivity
  have hb1 : b n ≤ 1 := by
    dsimp [b]
    apply (div_le_one (by positivity)).2
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hs4 : 4 < s n := by dsimp [s]; linarith
  have hs' : s n < 100/19 := sub_lt_self _ hbn
  have h := upper_sixth_with_slack v j hv Q c hQ he hc (s n) (b n) hs4 hs' hbn (ε*K/2) hslack
  filter_upwards [h] with X hX
  have heq : scale (v X) Q = K * directWindowScale (v X) := by
    dsimp only [scale,K,primeScaleConstant,directWindowScale]; ring
  rw [heq]
  change K*(exp (-eulerMascheroniConstant)/(1/6))*(upperLinearSieveFunction ((19/200*s n)/(1/6))+b n) < 4*K+ε*K/2 at hn
  change _ ≤ (_+ε*K/2)*_ at hX
  rw [← mul_assoc]
  apply hX.trans (mul_le_mul_of_nonneg_right _ (by unfold directWindowScale; positivity))
  linarith only [hn]

/-- Every genuine companion passes the sixth-root sieve. -/
theorem original_prime_window_upper (v : (X : ℕ) → Window X) (j : ℕ) (hv : InverseLogWindows v j)
    {Q c : ℕ} (hQ : 0 < Q) (he : 2 ∣ Q) (hc : c.Coprime Q) (hadm : (2*c+1).Coprime Q) :
    Upper (fun X => scale (v X) Q) (fun X => ((counts (v X) Q c).prime : ℝ)) 4 := by
  intro ε hε
  filter_upwards [original_sixth_root_window_upper v j hv hQ he hc ε hε, eventually_ge_atTop (2:ℕ)]
    with X hX hx
  have h : ((counts (v X) Q c).prime : ℝ) ≤ (sixthRootRows (v X) Q c).card := by
    exact_mod_cast prime_count_le_sifted (v X) Q c hadm hx
  exact h.trans hX

/-- The surviving composites counted here have squarefree companions with no
prime divisor below the project's roughness cutoff. -/
theorem original_composite_window_lower (v : (X : ℕ) → Window X) (j : ℕ) (hv : InverseLogWindows v j)
    {Q c : ℕ} (hQ : 0 < Q) (he : 2 ∣ Q) (hc : c.Coprime Q) (hcl : c < Q)
    (hadm : (2*c+1).Coprime Q) :
    Lower (fun X => scale (v X) Q)
      (fun X => (((rows (v X) Q c \ SGSignWords.genuine (v X) Q c).card : ℕ) : ℝ)) (sieveBase-4) := by
  intro ε hε
  filter_upwards [original_rough_window_lower v j hv hQ he hc hcl hadm (ε/2) (half_pos hε),
    original_prime_window_upper v j hv hQ he hc hadm (ε/2) (half_pos hε)] with X hl hu
  have hg : SGSignWords.genuine (v X) Q c ⊆ rows (v X) Q c := filter_subset _ _
  rw [card_sdiff_of_subset hg,Nat.cast_sub (card_le_card hg),SGSignWords.genuine_card]
  change (sieveBase-4-ε)*scale (v X) Q ≤ ((counts (v X) Q c).rough : ℝ)-(counts (v X) Q c).prime
  linarith only [hl,hu]

/-- Eventually at least 32.258 percent of the original rough rows in each
admissible window have a composite companion. -/
theorem eventual_rough_composite_share (v : (X : ℕ) → Window X) (j : ℕ) (hv : InverseLogWindows v j)
    {Q c : ℕ} (hQ : 0 < Q) (he : 2 ∣ Q) (hc : c.Coprime Q) (hcl : c < Q)
    (hadm : (2*c+1).Coprime Q) :
    ∀ᶠ X : ℕ in atTop, (32258/100000 : ℝ)*(counts (v X) Q c).rough ≤
      (((rows (v X) Q c \ SGSignWords.genuine (v X) Q c).card : ℕ) : ℝ) := by
  let δ : ℝ := 1/100000000
  have hδ : 0 < δ := by norm_num [δ]
  filter_upwards [original_rough_window_lower v j hv hQ he hc hcl hadm δ hδ,
    original_prime_window_upper v j hv hQ he hc hadm δ hδ] with X hl hu
  have hbal : 4+δ ≤ (1-32258/100000)*(sieveBase-δ) := by norm_num [δ,sieveBase]
  have hsc := mul_le_mul_of_nonneg_right hbal (scale_nonneg (v X) Q)
  have hr := mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 1-32258/100000)
  have hg : SGSignWords.genuine (v X) Q c ⊆ rows (v X) Q c := filter_subset _ _
  rw [card_sdiff_of_subset hg,Nat.cast_sub (card_le_card hg),SGSignWords.genuine_card]
  change _ ≤ ((counts (v X) Q c).rough : ℝ)-(counts (v X) Q c).prime
  rw [mul_assoc] at hsc
  linarith only [hu.trans (hsc.trans hr)]

/-- The finite population of original squarefree rough rows with a prime factor
in [(4X+1)^(19/200), X^(1/6)], with endpoints expressed by integer powers. -/
noncomputable def middleFactorRows {X : ℕ} (v : Window X) (Q c : ℕ) : Finset ℕ := by
  classical
  exact (rows v Q c).filter fun p => ∃ r ∈ factors p, (cap X)^19 ≤ r^200 ∧ r^6 ≤ X

private theorem sixthRootCutoff_spec (X r : ℕ) :
    r ≤ powerSieveCutoff (1/6) X ↔ r^6 ≤ X := by
  unfold powerSieveCutoff
  rw [Nat.le_floor_iff (rpow_nonneg (Nat.cast_nonneg X) _)]
  rw [← Real.rpow_le_rpow_iff (Nat.cast_nonneg r) (rpow_nonneg (Nat.cast_nonneg X) _) (by norm_num : (0:ℝ)<6)]
  rw [← Real.rpow_mul (Nat.cast_nonneg X), show (1/6:ℝ)*6=1 by norm_num, rpow_one]
  norm_cast

theorem middleFactorRows_eq_sdiff {X : ℕ} (v : Window X) (Q c : ℕ) (hadm : (2*c+1).Coprime Q) :
    middleFactorRows v Q c = rows v Q c \ sixthRootRows v Q c := by
  classical
  ext p
  rw [Finset.mem_sdiff]
  simp only [middleFactorRows,mem_filter]
  by_cases hr : p ∈ rows v Q c
  · simp only [hr,true_and]
    obtain ⟨hi,hp,hm,_,hrough⟩ := mem_filter.mp hr
    obtain ⟨hl,hhi⟩ := mem_Ioc.mp hi
    have hmod : p ≡ c [MOD Q] := by change p%Q = c%Q; rw [← hm, Nat.mod_mod]
    have hhi' : p ∈ sixthRootRows v Q c ↔ ∀ r, r.Prime → r ≤ powerSieveCutoff (1/6) X → ¬ r ∣ companion p := by
      rw [sixthRootRows,mem_direct_rows hadm]
      simp only [hl,hhi,hp,hmod,true_and,companion]
    rw [hhi']
    push Not
    have hne : companion p ≠ 0 := by simp [companion]
    constructor
    · rintro ⟨r,hr,_,hle⟩
      obtain ⟨pr,hd⟩ := (Nat.mem_primeFactorsList hne).mp hr
      exact ⟨r,pr,(sixthRootCutoff_spec X r).mpr hle,hd⟩
    · rintro ⟨r,pr,hle,hd⟩
      have hf : r ∈ factors p := (Nat.mem_primeFactorsList hne).mpr ⟨pr,hd⟩
      exact ⟨r,hf,hrough r hf,(sixthRootCutoff_spec X r).mp hle⟩
  · simp [hr]

theorem middleFactorRows_composite {X p : ℕ} (v : Window X) {Q c : ℕ}
    (hp : p ∈ middleFactorRows v Q c) : ¬ (companion p).Prime := by
  classical
  obtain ⟨hr,r,hrf,_,hpow⟩ := mem_filter.mp hp
  have hpr := Nat.prime_of_mem_primeFactorsList (show r ∈ (companion p).primeFactorsList from hrf)
  have hd := (Nat.mem_primeFactorsList (by simp [companion] : companion p ≠ 0)).mp hrf
  have hlim : r ≤ X := (Nat.le_self_pow (by decide : 6 ≠ 0) r).trans hpow
  have hpgt := (mem_Ioc.mp (mem_filter.mp hr).1).1
  have hxl := v.left
  intro hprime
  have heq := ((Nat.dvd_prime hprime).mp hd.2).resolve_left hpr.ne_one
  unfold companion at heq
  omega

private theorem rough_le_middle_add_sixth {X : ℕ} (v : Window X) (Q c : ℕ) (hadm : (2*c+1).Coprime Q) :
    ((counts v Q c).rough : ℝ) ≤ ((middleFactorRows v Q c).card : ℝ) + (sixthRootRows v Q c).card := by
  have hcard := card_sdiff_add_card_inter (rows v Q c) (sixthRootRows v Q c)
  have hsub := card_le_card (inter_subset_right (s₁:=rows v Q c) (s₂:=sixthRootRows v Q c))
  have hnat : (counts v Q c).rough ≤ (middleFactorRows v Q c).card + (sixthRootRows v Q c).card := by
    rw [middleFactorRows_eq_sdiff _ Q c hadm]
    change (rows v Q c).card ≤ _
    omega
  exact_mod_cast hnat

/-- Localized lower bound on actual, squarefree composite companions. A factor in
the indicated interval is present on every counted row. -/
theorem original_middle_factor_window_lower (v : (X : ℕ) → Window X) (j : ℕ) (hv : InverseLogWindows v j)
    {Q c : ℕ} (hQ : 0 < Q) (he : 2 ∣ Q) (hc : c.Coprime Q) (hcl : c < Q)
    (hadm : (2*c+1).Coprime Q) :
    Lower (fun X => scale (v X) Q) (fun X => ((middleFactorRows (v X) Q c).card : ℝ)) (sieveBase-4) := by
  intro ε hε
  filter_upwards [original_rough_window_lower v j hv hQ he hc hcl hadm (ε/2) (half_pos hε),
    original_sixth_root_window_upper v j hv hQ he hc (ε/2) (half_pos hε)] with X hl hu
  linarith only [hl,hu,rough_le_middle_add_sixth (v X) Q c hadm]

theorem eventual_middle_factor_share (v : (X : ℕ) → Window X) (j : ℕ) (hv : InverseLogWindows v j)
    {Q c : ℕ} (hQ : 0 < Q) (he : 2 ∣ Q) (hc : c.Coprime Q) (hcl : c < Q)
    (hadm : (2*c+1).Coprime Q) :
    ∀ᶠ X : ℕ in atTop, (32258/100000 : ℝ)*(counts (v X) Q c).rough ≤
      ((middleFactorRows (v X) Q c).card : ℝ) := by
  let δ : ℝ := 1/100000000
  have hδ : 0 < δ := by norm_num [δ]
  filter_upwards [original_rough_window_lower v j hv hQ he hc hcl hadm δ hδ,
    original_sixth_root_window_upper v j hv hQ he hc δ hδ] with X hl hu
  have hbal : 4+δ ≤ (1-32258/100000)*(sieveBase-δ) := by norm_num [δ,sieveBase]
  have hsc := mul_le_mul_of_nonneg_right hbal (scale_nonneg (v X) Q)
  rw [mul_assoc] at hsc
  have hr := mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 1-32258/100000)
  linarith only [hu.trans (hsc.trans hr),rough_le_middle_add_sixth (v X) Q c hadm]

end SGDirectRosser

#print axioms SGDirectRosser.original_prime_window_upper
#print axioms SGDirectRosser.original_composite_window_lower
#print axioms SGDirectRosser.eventual_rough_composite_share
#print axioms SGDirectRosser.original_sixth_root_window_upper
#print axioms SGDirectRosser.middleFactorRows_eq_sdiff
#print axioms SGDirectRosser.middleFactorRows_composite
#print axioms SGDirectRosser.original_middle_factor_window_lower
#print axioms SGDirectRosser.eventual_middle_factor_share

namespace SGDirectRosser

open Finset Filter Real Chen.LinearSieve SophieGermain

noncomputable def markExponent (X k : ℕ) : ℝ := log k/log (cap X)

theorem markExponent_bounds {X Q k : ℕ} (hx : 0<X) (hk : k ∈ directMarks X Q) :
    19/200 ≤ markExponent X k ∧ markExponent X k < 5/16 := by
  have hkp := (directMarks_spec X Q).1 k hk
  have ha := (mem_filter.mp hk).2
  have hlo : (cap X)^19 ≤ k^200 := not_lt.mp (fun h => ha.1.not_ge ((roughCutoff_spec X k).mpr h))
  have hhi : k^16 < (cap X)^5 := ha.2.1
  have hc : (1:ℝ) < cap X := by exact_mod_cast (show 1 < cap X by unfold cap; omega)
  have hlog := log_pos hc
  have hk0 : (0:ℝ) < k := by exact_mod_cast hkp.pos
  have hl := log_le_log (pow_pos (zero_lt_one.trans hc) 19)
    (by exact_mod_cast hlo : (cap X:ℝ)^19 ≤ (k:ℝ)^200)
  have hu := log_lt_log (pow_pos hk0 16) (by exact_mod_cast hhi : (k:ℝ)^16 < (cap X:ℝ)^5)
  rw [log_pow,log_pow] at hl hu
  unfold markExponent
  constructor
  · exact (le_div_iff₀ hlog).2 (by norm_num at hl ⊢; linarith)
  · exact (div_lt_iff₀ hlog).2 (by norm_num at hu ⊢; linarith)

private theorem mark_power_bound {X Q k : ℕ} (hx : 0<X) (hk : k ∈ directMarks X Q) :
    (k:ℝ) ≤ ((roughCutoff X:ℝ)+1)^(markExponent X k/(19/200)) := by
  let α : ℝ := 19/200
  let t := markExponent X k
  have hc : (1:ℝ) < cap X := by exact_mod_cast (show 1 < cap X by unfold cap; omega)
  have hc0 := zero_lt_one.trans hc
  have hk0 : (0:ℝ)<k := by exact_mod_cast ((directMarks_spec X Q).1 k hk).pos
  have hα : 0<α := by norm_num [α]
  have ht : 0 ≤ t := hα.le.trans (markExponent_bounds hx hk).1
  have hy : 0 < (cap X:ℝ)^α := rpow_pos_of_pos hc0 _
  have hceil : 1 ≤ ⌈(cap X:ℝ)^α⌉₊ := Nat.ceil_pos.mpr hy
  have he : (roughCutoff X:ℝ)+1 = (⌈(cap X:ℝ)^α⌉₊:ℝ) := by exact_mod_cast Nat.sub_add_cancel hceil
  have hid : (cap X:ℝ)^t = k := by
    dsimp only [t,markExponent]
    rw [rpow_def_of_pos hc0, show log (cap X) * (log k/log (cap X)) = log k by field_simp [(log_pos hc).ne'],exp_log hk0]
  calc
    (k:ℝ) = ((cap X:ℝ)^α)^(t/α) := by rw [← rpow_mul hc0.le, show α*(t/α)=t by field_simp,hid]
    _ ≤ _ := rpow_le_rpow hy.le (he ▸ Nat.le_ceil _) (div_nonneg ht hα.le)

/-- The level of the marked subsequence has precisely the intended parameter
at the logarithmic position of the marked prime. -/
noncomputable def markedLevel (X k : ℕ) (s : ℝ) : ℝ :=
  parameterLevel X (s-markExponent X k/(19/200))

theorem marked_levels_feasible (Q : ℕ) (hQ : 0<Q) (B s L₀ : ℝ)
    (hB : 0≤B) (hs : 5≤s) (hs' : s<100/19) :
    ∀ᶠ X : ℕ in atTop, ∃ D : ℕ, (Q*D:ℕ) ≤ sqrt X/(log (2*X:ℕ))^B ∧
      ∀ k ∈ directMarks X Q, 1 < markedLevel X k s ∧ markedLevel X k s ≤ (D/k:ℕ) ∧
        L₀ ≤ markedLevel X k s ∧
        sieveParameter (markedLevel X k s) (roughCutoff X+1) = s-markExponent X k/(19/200) ∧
        3/2 ≤ s-markExponent X k/(19/200) ∧ s-markExponent X k/(19/200) ≤ 9/2 := by
  have hs0 : 0<s := by linarith
  have hD := parameterLevel_bv (2*Q) (by omega) s B hs0 hs' hB
  have htop : Tendsto (fun X : ℕ => (roughCutoff X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp cutoff_top
  filter_upwards [hD,htop.eventually (eventually_ge_atTop L₀),
    cutoff_top.eventually (eventually_ge_atTop 2),eventually_ge_atTop (1:ℕ)] with X hd hL₀ hz hx
  let N := ⌈parameterLevel X s⌉₊
  refine ⟨2*N,?_,?_⟩
  · simpa only [N,mul_left_comm,mul_assoc] using hd
  · intro k hk
    let u := markExponent X k / (19/200)
    have hb := markExponent_bounds hx hk
    have h1 : 3/2 ≤ s-u := by dsimp only [u]; linarith [hb.2]
    have h2 : s-u ≤ 9/2 := by dsimp only [u]; linarith [hb.1]
    have hbase : 1 < (roughCutoff X:ℝ)+1 := by exact_mod_cast (show 1 < roughCutoff X+1 by omega)
    have hpos := zero_lt_one.trans hbase
    have hL : (roughCutoff X:ℝ)+1 ≤ markedLevel X k s := by
      change _ ≤ ((roughCutoff X:ℝ)+1)^(s-u)
      exact self_le_rpow_of_one_le hbase.le (by linarith)
    have hk0 : (0:ℝ)<k := by exact_mod_cast ((directMarks_spec X Q).1 k hk).pos
    have hlo : 1<markedLevel X k s := hbase.trans_le hL
    have hprod : (k:ℝ)*markedLevel X k s ≤ parameterLevel X s := by
      calc
        _ ≤ ((roughCutoff X:ℝ)+1)^u * ((roughCutoff X:ℝ)+1)^(s-u) :=
          mul_le_mul_of_nonneg_right (mark_power_bound hx hk) (zero_le_one.trans hlo.le)
        _ = _ := by rw [← rpow_add hpos,show u+(s-u)=s by ring]; rfl
    have hN : parameterLevel X s ≤ (N:ℝ) := Nat.le_ceil _
    have hkle : (k:ℝ) ≤ (N:ℝ) :=
      (le_mul_of_one_le_right hk0.le hlo.le).trans (hprod.trans hN)
    have hint : ⌈markedLevel X k s⌉₊ ≤ (2*N)/k := by
      apply (Nat.le_div_iff_mul_le ((directMarks_spec X Q).1 k hk).pos).mpr
      apply (Nat.cast_le (α:=ℝ)).mp
      push_cast
      have ht := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (zero_le_one.trans hlo.le)).le hk0.le
      nlinarith only [ht,hprod,hN,hkle]
    exact ⟨hlo,(Nat.le_ceil _).trans (by exact_mod_cast hint),
      (show L₀ ≤ (roughCutoff X:ℝ)+1 by linarith).trans hL,
      parameterLevel_exact (by omega) _,h1,h2⟩

end SGDirectRosser

namespace SGDirectRosser

open Finset Filter Real Chen.LinearSieve SophieGermain

/-- A level-free estimate on the actual marked count: the upper sieve is
evaluated at the explicit exponent s - log(k)/(α log(4X+1)) for every mark. -/
theorem original_marked_upper_discrete {Q c : ℕ} (hQ : 0<Q) (he : 2 ∣ Q) (hc : c.Coprime Q)
    (hcl : c<Q) (hadm : (2*c+1).Coprime Q) (A s ε : ℝ) (hA : 0<A) (hs : 5≤s)
    (hs' : s<100/19) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ v : Window X,
      log v.lo*((counts v Q c).marked:ℝ) ≤
        (∑ k ∈ directMarks X Q, (((v.hi-v.lo:ℕ):ℝ)/Q.totient/k.totient) *
          (primeSieveProduct Q (roughCutoff X) *
          (upperLinearSieveFunction (s-markExponent X k/(19/200))+ε))) +
          C*X/(log X)^A := by
  obtain ⟨B,C,L₀,hB,hC,hbv⟩ :=
    original_marked_upper_compact A (3/2) (9/2) ε hA (by norm_num) (by norm_num) hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hbv,marked_levels_feasible Q hQ B s L₀ hB.le hs hs'] with X hx hh
  obtain ⟨D,hD,hl⟩ := hh
  intro v
  have h := hx v Q c D hQ he hc hcl hadm hD (fun k => markedLevel X k s)
    (fun k hk => (hl k hk).1) (fun k hk => (hl k hk).2.1) (fun k hk => (hl k hk).2.2.1)
    (fun k hk => ((hl k hk).2.2.2.1).symm ▸ (hl k hk).2.2.2.2.1)
    (fun k hk => ((hl k hk).2.2.2.1).symm ▸ (hl k hk).2.2.2.2.2)
  apply h.trans_eq
  congr 1
  exact sum_congr rfl (fun k hk => by rw [(hl k hk).2.2.2.1])

end SGDirectRosser

#print axioms SGDirectRosser.marked_levels_feasible
#print axioms SGDirectRosser.original_marked_upper_discrete

namespace SGDirectRosser

open Set Real Filter MeasureTheory Chen Chen.LinearSieve
open scoped Topology

noncomputable def markedFactorPrimes (T : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊T^(19/200:ℝ)⌋₊ ⌊T^(5/16:ℝ)⌋₊).filter Nat.Prime

noncomputable def markedFactorWeight (s T p : ℝ) :=
  upperLinearSieveFunction (s - (log p / log T)/(19/200))

noncomputable def markedProfile (s : ℝ) := ∫ t in (19/200:ℝ)..(5/16),
  upperLinearSieveFunction (s-t/(19/200))/t

private theorem weight_rescale {T : ℝ} (hT : 1 < T) (s : ℝ) :
    markedFactorWeight s T = upperSievePrimeWeight (s/10) (T^(19/20:ℝ)) := by
  funext t
  unfold markedFactorWeight upperSievePrimeWeight normalizedLog
  rw [log_rpow (by linarith : 0 < T)]
  congr 1
  field_simp [(log_pos hT).ne']
  ring

private theorem range_rescale {T : ℝ} (hT : 1 < T) :
    Icc (T^(19/200:ℝ)) (T^(5/16:ℝ)) ⊆
      Icc ((T^(19/20:ℝ))^(1/10:ℝ)) ((T^(19/20:ℝ))^(1/3:ℝ)) := by
  have ht0 : 0 ≤ T := by linarith
  rw [←rpow_mul ht0,←rpow_mul ht0]
  apply Set.Icc_subset_Icc <;> apply rpow_le_rpow_of_exponent_le hT.le <;> norm_num

/-- The prime sum with the marked profile approaches its exponent integral.
The error estimate is uniform over all level parameters at least five. -/
theorem eventually_marked_prime_sum (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ s : ℝ, 5 ≤ s →
      |(∑ p ∈ markedFactorPrimes T, markedFactorWeight s T p / p) - markedProfile s| < ε := by
  filter_upwards [eventually_uniform_error_above_rpow (c := (19/200:ℝ)) (by norm_num)
    (show 0 < ε/20 by positivity),eventually_gt_atTop (1:ℝ)] with T hE hT
  intro s hs
  let Y := T^(19/20:ℝ)
  have hY : 1 < Y := one_lt_rpow hT (by norm_num)
  have hs' : 29/60 < s/10 := by linarith
  have hl : 1 < T^(19/200:ℝ) := one_lt_rpow hT (by norm_num)
  have hab : T^(19/200:ℝ) ≤ T^(5/16:ℝ) := rpow_le_rpow_of_exponent_le hT.le (by norm_num)
  have sub := range_rescale hT
  have diff : ∀ t ∈ Icc (T^(19/200:ℝ)) (T^(5/16:ℝ)),
      DifferentiableAt ℝ (upperSievePrimeWeight (s/10) Y) t := by
    intro t ht
    exact (hasDerivAt_upperSievePrimeWeight _ _ _ (by linarith [ht.1])
      (by linarith [upperSievePrimeWeight_argument (s/10) Y t hs' hY (sub ht)])).differentiableAt
  have ha := upperSievePrimeWeight_bounds (s/10) Y _ hs' hY (sub ⟨le_rfl,hab⟩)
  have hb := upperSievePrimeWeight_bounds (s/10) Y _ hs' hY (sub ⟨hab,le_rfl⟩)
  have err := abs_primeReciprocal_abel_error_le hl hab (show 0 ≤ ε/20 by positivity)
    (upperSievePrimeWeight (s/10) Y) diff
    ((continuousOn_deriv_upperSievePrimeWeight (s/10) Y hs' hY).mono sub).integrableOn_Icc
    (fun t ht => hE t ht.1) ha.1 hb.1
    (fun t ht => deriv_upperSievePrimeWeight_nonneg (s/10) Y t hs' hY (sub (Ioc_subset_Icc_self ht)))
  have hconst := mul_le_mul_of_nonneg_left hb.2 (show 0 ≤ 2*(ε/20) by positivity)
  rw [← weight_rescale hT s] at err hconst
  have hi := integral_normalizedLog_weight T (19/200) (5/16) hT (by norm_num) (by norm_num)
    (fun t => upperLinearSieveFunction (s-t/(19/200)))
  change (∫ t in Ioc (T^(19/200:ℝ)) (T^(5/16:ℝ)),
      markedFactorWeight s T t/(t*log t)) = markedProfile s at hi
  rw [hi] at err
  have hh := err.trans hconst
  have hh' := hh.trans_lt (show 2*(ε/20)*5 < ε by linarith)
  simpa only [markedFactorPrimes,div_eq_mul_inv] using hh'

theorem marked_prime_sum_limit (s : ℝ) (hs : 5 ≤ s) :
    Tendsto (fun T : ℝ => ∑ p ∈ markedFactorPrimes T, markedFactorWeight s T p / p)
      atTop (𝓝 (markedProfile s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_marked_prime_sum ε hε] with T hT
  simpa only [Real.dist_eq] using hT s hs

theorem marked_totient_sum_limit (s : ℝ) (hs : 5 ≤ s) :
    Tendsto (fun T : ℝ => ∑ p ∈ markedFactorPrimes T, markedFactorWeight s T p / p.totient)
      atTop (𝓝 (markedProfile s)) := by
  let U (T : ℝ) := ∑ p ∈ markedFactorPrimes T, markedFactorWeight s T p / p
  let V (T : ℝ) := ∑ p ∈ markedFactorPrimes T, markedFactorWeight s T p / p.totient
  have hu : Tendsto U atTop (𝓝 (markedProfile s)) := marked_prime_sum_limit s hs
  have hd : Tendsto (fun T : ℝ => T^(19/200:ℝ)-1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) (tendsto_rpow_atTop (by norm_num))
  have bound : ∀ᶠ T : ℝ in atTop, 0 ≤ V T-U T ∧ V T-U T ≤ U T/(T^(19/200:ℝ)-1) := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    have hl : 1 < T^(19/200:ℝ) := one_lt_rpow hT (by norm_num)
    have pt (p : ℕ) (hp : p ∈ markedFactorPrimes T) := by
      obtain ⟨hi,prime⟩ := Finset.mem_filter.mp hp
      obtain ⟨hmin,hmax⟩ := Finset.mem_Ioc.mp hi
      have hy : T^(19/200:ℝ) < p := (Nat.floor_lt' prime.ne_zero).mp hmin
      have htop : (p:ℝ) ≤ T^(5/16:ℝ) := (Nat.le_floor_iff (by positivity)).mp hmax
      have hwt : 0 ≤ markedFactorWeight s T p := by
        rw [weight_rescale hT s]
        exact (upperSievePrimeWeight_bounds (s/10) _ _ (by linarith) (one_lt_rpow hT (by norm_num))
          (range_rescale hT ⟨hy.le,htop⟩)).1
      exact weighted_totient_reciprocal_error p prime (T^(19/200:ℝ)) _ hl hy.le hwt
    dsimp only [V,U]
    rw [← Finset.sum_sub_distrib,Finset.sum_div]
    exact ⟨Finset.sum_nonneg (fun p hp => (pt p hp).1),Finset.sum_le_sum (fun p hp => (pt p hp).2)⟩
  have hdiff := squeeze_zero' (bound.mono fun _ h => h.1) (bound.mono fun _ h => h.2) (hu.div_atTop hd)
  simpa only [sub_add_cancel,zero_add] using hdiff.add hu

end SGDirectRosser

#print axioms SGDirectRosser.eventually_marked_prime_sum
#print axioms SGDirectRosser.marked_totient_sum_limit

namespace SGDirectRosser

open Finset Filter Real Chen.LinearSieve SophieGermain

private theorem lower_root_lt (X k : ℕ) :
    (cap X:ℝ)^(19/200:ℝ)<k ↔ (cap X)^19 < k^200 := by
  rw [← rpow_lt_rpow_iff (rpow_nonneg (by positivity) _) (Nat.cast_nonneg k) (by norm_num : (0:ℝ)<200),
    ← rpow_mul (by positivity),show (19/200:ℝ)*200=19 by norm_num]
  norm_cast

private theorem upper_root_le (X k : ℕ) :
    (k:ℝ)≤(cap X:ℝ)^(5/16:ℝ) ↔ k^16 ≤ (cap X)^5 := by
  rw [← rpow_le_rpow_iff (Nat.cast_nonneg k) (rpow_nonneg (by positivity) _) (by norm_num : (0:ℝ)<16),
    ← rpow_mul (by positivity),show (5/16:ℝ)*16=5 by norm_num]
  norm_cast

/-- The endpoints cannot be primes: at the two rational power cutoffs their
prime valuations would force 19 to divide 200 or 5 to divide 16. -/
theorem directMarks_eq_factorPrimes (Q : ℕ) (hQ : 0<Q) :
    ∀ᶠ X : ℕ in atTop, directMarks X Q = markedFactorPrimes (cap X) := by
  filter_upwards [cutoff_top.eventually (eventually_ge_atTop Q)] with X hlarge
  ext k
  have hl' (hk : k.Prime) : (cap X)^19 ≠ k^200 := by
    intro he
    have h := congrArg (fun n : ℕ => n.factorization k) he
    simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, hk.factorization_self] at h
    omega
  have hu' (hk : k.Prime) : k^16 ≠ (cap X)^5 := by
    intro he
    have h := congrArg (fun n : ℕ => n.factorization k) he
    simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, hk.factorization_self] at h
    omega
  have ha : (0:ℝ) ≤ (cap X:ℝ)^(19/200:ℝ) := by positivity
  have hb : (0:ℝ) ≤ (cap X:ℝ)^(5/16:ℝ) := by positivity
  constructor
  · intro h
    obtain ⟨hm,hl,hu,_⟩ := mem_filter.mp h
    have hk := (Nat.mem_primesLE.mp hm).2
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨(Nat.floor_lt ha).mpr ((lower_root_lt X k).mpr ?_),
      Nat.le_floor ((upper_root_le X k).mpr hu.le)⟩,hk⟩
    exact lt_of_le_of_ne (not_lt.mp (fun he => hl.not_ge ((roughCutoff_spec X k).mpr he))) (hl' hk)
  · intro h
    obtain ⟨hm,hk⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    have hlt := (lower_root_lt X k).mp ((Nat.floor_lt ha).mp hl)
    have hcut : roughCutoff X < k := lt_of_not_ge (fun h =>
      hlt.not_ge ((roughCutoff_spec X k).mp h).le)
    have hu'' := (Nat.le_floor_iff hb).mp hu
    have hcap : k ≤ cap X := by
      apply (Nat.cast_le (α:=ℝ)).mp
      exact hu''.trans (rpow_le_self_of_one_le (by exact_mod_cast (show 1≤cap X by unfold cap;omega))
        (by norm_num))
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hcap,hk⟩,hcut,
      lt_of_le_of_ne ((upper_root_le X k).mp hu'') (hu' hk),
      fun hd => (Nat.le_of_dvd hQ hd).not_gt (hlarge.trans_lt hcut)⟩

theorem direct_marked_sum_limit (Q : ℕ) (hQ : 0<Q) (s : ℝ) (hs : 5≤s) :
    Tendsto (fun X : ℕ => ∑ k ∈ directMarks X Q,
      upperLinearSieveFunction (s - markExponent X k/(19/200))/k.totient)
      atTop (nhds (markedProfile s)) := by
  have ht : Tendsto (fun X : ℕ => (cap X:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun X => by exact_mod_cast (show X≤cap X by unfold cap; omega))
      tendsto_natCast_atTop_atTop
  apply ((marked_totient_sum_limit s hs).comp ht).congr'
  filter_upwards [directMarks_eq_factorPrimes Q hQ] with X h
  rw [h]
  rfl

end SGDirectRosser

namespace SGDirectRosser

open Set Real Filter MeasureTheory Chen Chen.LinearSieve SophieGermain
open scoped Topology

/-- Continuity of the marked exponent integral near the limiting sieve level. -/
theorem continuousAt_markedProfile {s : ℝ} (hs : 5 < s) : ContinuousAt markedProfile s := by
  let H (r t : ℝ) := upperLinearSieveFunction (max (3/2) (r-t/(19/200))) / max (19/200) t
  have hc : Continuous H.uncurry := by
    rw [continuous_iff_continuousAt]
    intro p
    have harg : 1 < max (3/2:ℝ) (p.1-p.2/(19/200)) := lt_of_lt_of_le (by norm_num) (le_max_left ..)
    have ha := continuousOn_upperLinearSieveFunction.continuousAt (Ioi_mem_nhds harg)
    have hb : ContinuousAt (fun q : ℝ × ℝ => max (3/2:ℝ) (q.1-q.2/(19/200))) p := by fun_prop
    have hc' := ContinuousAt.comp' (f := fun q : ℝ × ℝ => max (3/2:ℝ) (q.1-q.2/(19/200)))
      (x := p) ha hb
    apply hc'.div (show ContinuousAt (fun q : ℝ × ℝ => max (19/200:ℝ) q.2) p by fun_prop)
    exact (lt_of_lt_of_le (by norm_num : (0:ℝ)<19/200) (le_max_left ..)).ne'
  have hh := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc (19/200) (5/16)).continuousAt (x := s)
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hs] with r hr
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by norm_num)] at ht
  have harg : 3/2 ≤ r-t/(19/200) := by linarith [ht.2]
  simp [H,max_eq_right harg,max_eq_right ht.1]

theorem continuousAt_markedProfile_endpoint : ContinuousAt markedProfile (100/19) :=
  continuousAt_markedProfile (by norm_num)

/-- Letting fixed levels increase to the endpoint gives the same upper
asymptotic for any population and any nonnegative normalization. -/
theorem marked_endpoint_of_fixed {B population : ℕ → ℝ} {d : ℝ} (hB : ∀ X, 0 ≤ B X)
    (h : ∀ s : ℝ, 5 ≤ s → s < 100/19 → Upper B population (d*markedProfile s)) :
    Upper B population (d*markedProfile (100/19)) := by
  let seq (n : ℕ) : ℝ := 100/19-1/((n:ℝ)+4)
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+4)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => by
      change (n:ℝ) ≤ (n:ℝ)+4; linarith) tendsto_natCast_atTop_atTop)
  have hseq : Tendsto seq atTop (𝓝 (100/19)) := by simpa [seq] using tendsto_const_nhds.sub ht
  have hlim := (continuousAt_markedProfile_endpoint.tendsto.comp hseq).const_mul d
  intro ε hε
  obtain ⟨n,hn⟩ := (hlim.eventually (eventually_lt_nhds (lt_add_of_pos_right _ (half_pos hε)))).exists
  have hx : 0 < (n:ℝ)+4 := by positivity
  have hn' : 1/((n:ℝ)+4) ≤ 1/4 := (div_le_iff₀ hx).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hl : 5 ≤ seq n := by dsimp [seq]; linarith
  have hu : seq n < 100/19 := sub_lt_self _ (by positivity)
  change d*markedProfile (seq n) < d*markedProfile (100/19)+ε/2 at hn
  filter_upwards [h (seq n) hl hu (ε/2) (half_pos hε)] with X hX
  exact hX.trans (mul_le_mul_of_nonneg_right (by linarith) (hB X))

end SGDirectRosser

#print axioms SGDirectRosser.continuousAt_markedProfile_endpoint
#print axioms SGDirectRosser.marked_endpoint_of_fixed

namespace SGDirectRosser

open Finset Filter Real Chen Chen.LinearSieve SophieGermain
open scoped Topology

/-- Fixed-level marked upper estimate, with a multiplicative slack for the
uniform Rosser polynomial. All scale, window and BV errors have disappeared. -/
theorem marked_window_slack (v : (X : ℕ) → Window X) (j : ℕ) (hv : InverseLogWindows v j)
    {Q c : ℕ} (hQ : 0<Q) (he : 2 ∣ Q) (hc : c.Coprime Q) (hcl : c<Q)
    (hadm : (2*c+1).Coprime Q) (s ρ : ℝ) (hs : 5≤s) (hs' : s<100/19) (hρ : 0<ρ) :
    Upper (fun X => directWindowScale (v X)) (fun X => ((counts (v X) Q c).marked:ℝ))
      (directDensity Q*(1+ρ)*markedProfile s) := by
  obtain ⟨C,hC,hbv⟩ := original_marked_upper_discrete hQ he hc hcl hadm (j+4:ℕ) s ρ
    (by positivity) hs hs' hρ
  obtain ⟨d,_,hd,_,hwin⟩ := hv
  let H (X:ℕ) := ∑ k ∈ directMarks X Q,
    upperLinearSieveFunction (s-markExponent X k/(19/200))/k.totient
  have hH := direct_marked_sum_limit Q hQ s hs
  have hV : Tendsto (fun X:ℕ => primeSieveProduct Q (roughCutoff X)*log X/Q.totient)
      atTop (𝓝 (directDensity Q)) := by
    have hh := ((product_log_cap Q hQ.ne').div log_cap_ratio one_ne_zero).div_const (Q.totient:ℝ)
    apply (show Tendsto _ _ (𝓝 (directDensity Q)) by simpa only [div_one,directDensity] using hh).congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with X hx
    have hlx : log (X:ℝ)≠0 := (log_pos (by exact_mod_cast (show 1<X by omega))).ne'
    have hlc : log (cap X:ℝ)≠0 := (log_pos (by exact_mod_cast (show 1<cap X by unfold cap;omega))).ne'
    change (primeSieveProduct Q (roughCutoff X)*log (cap X)/(log (cap X)/log X))/Q.totient = _
    field_simp
  have hzero : Tendsto (fun X : ℕ => (C/d)/(log X)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (α:=ℝ) (by decide : 3 ≠ 0)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have heff := ((((hV.mul_const (1+ρ)).mul hH).add hzero).mul (log_cap_ratio.pow 2))
  simp only [add_zero,one_pow,mul_one] at heff
  intro ε hε
  have hu := heff.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε))
  filter_upwards [hu,hbv,hwin,eventually_ge_atTop (2:ℕ)] with X hlim hb hw hx
  let W : ℝ := ((v X).hi-(v X).lo:ℕ)
  let V := primeSieveProduct Q (roughCutoff X)
  let lx := log (X:ℝ)
  let ℓ := log (cap X:ℝ)
  let R : ℝ := (counts (v X) Q c).marked
  have hφ : (0:ℝ)<Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hx0 : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hlx : 0<lx := log_pos (by exact_mod_cast (show 1<X by omega))
  have hℓ : 0<ℓ := log_pos (by exact_mod_cast (show 1<cap X by unfold cap;omega))
  have wid : d*(X:ℝ)/lx^j ≤ W := hw.1
  have hw0 : 0<W := lt_of_lt_of_le (by positivity) wid
  have hwrec : 1/W ≤ lx^j/(d*X) := by
    rw [div_le_div_iff₀ hw0 (mul_pos hd hx0),one_mul,mul_comm _ W]
    exact (div_le_iff₀ (pow_pos hlx j)).mp wid
  have hso := directPrimes_spec Q (roughCutoff X)
  have hv0 : 0 ≤ V := by
    dsimp only [V]
    rw [← direct_product]
    exact (primeDensity_sieveProduct_pos _ hso.1 hso.2.1 _).le
  have hh := hb (v X)
  rw [rpow_natCast] at hh
  have hsum :
      (∑ k ∈ directMarks X Q, W/Q.totient/k.totient *
        (V*(upperLinearSieveFunction (s-markExponent X k/(19/200))+ρ))) ≤
        (W/Q.totient*V*(1+ρ))*H X := by
    dsimp only [H]
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    have hr := markExponent_bounds (show 0<X by omega) hk
    have harg : 1 < s-markExponent X k/(19/200) := by linarith [hr.2]
    have hf := upperLinearSieveFunction_ge_one _ harg
    have hplus : upperLinearSieveFunction (s-markExponent X k/(19/200))+ρ ≤
        (1+ρ)*upperLinearSieveFunction (s-markExponent X k/(19/200)) := by
      nlinarith [mul_le_mul_of_nonneg_left hf hρ.le]
    calc
      _ ≤ (W/Q.totient/k.totient)*(V*((1+ρ)*upperLinearSieveFunction (s-markExponent X k/(19/200)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hplus hv0) (by positivity)
      _ = _ := by ring
  have hlog : lx ≤ log ((v X).lo:ℝ) := log_le_log hx0 (by exact_mod_cast (v X).left)
  have hm : lx*R ≤ W/Q.totient*V*(1+ρ)*H X + C*X/lx^(j+4) :=
    (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg _)).trans
      (hh.trans (_root_.add_le_add hsum le_rfl))
  have herr : (C*X/lx^(j+4))*lx/W ≤ (C/d)/lx^3 := by
    calc
      _ = (C*X/lx^(j+4)*lx)*(1/W) := by ring
      _ ≤ (C*X/lx^(j+4)*lx)*(lx^j/(d*X)) := by gcongr
      _ = _ := by rw [pow_add]; field_simp
  have hnorm : R*lx^2/W ≤ V*lx/Q.totient*(1+ρ)*H X + (C/d)/lx^3 := by
    calc
      _ = (lx*R)*lx/W := by ring
      _ ≤ (W/Q.totient*V*(1+ρ)*H X+C*X/lx^(j+4))*lx/W := by gcongr
      _ = V*lx/Q.totient*(1+ρ)*H X + (C*X/lx^(j+4))*lx/W := by field_simp
      _ ≤ _ := by linarith only [herr]
  change (V*lx/Q.totient*(1+ρ)*H X+(C/d)/lx^3)*(ℓ/lx)^2 <
    directDensity Q*(1+ρ)*markedProfile s+ε at hlim
  change R ≤ (directDensity Q*(1+ρ)*markedProfile s+ε)*(W/ℓ^2)
  have hfinal : R*ℓ^2/W ≤ directDensity Q*(1+ρ)*markedProfile s+ε := by
    calc
      _ = (R*lx^2/W)*(ℓ/lx)^2 := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)).trans hlim.le
  calc
    _ = (R*ℓ^2/W)*(W/ℓ^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hfinal (by positivity)

end SGDirectRosser

#print axioms SGDirectRosser.marked_window_slack

namespace SGDirectRosser

open Filter Real Chen Chen.LinearSieve SophieGermain
open scoped Topology

theorem marked_window_of_slack (v : (X : ℕ) → Window X) {Q : ℕ} (hQ : 0 < Q)
    (population : ℕ → ℝ) (hsum : ∀ s : ℝ, 5 ≤ s → s < 100/19 → ∀ ρ : ℝ, 0 < ρ →
      Upper (fun X => directWindowScale (v X)) population
        (directDensity Q * (1+ρ) * markedProfile s)) :
    Upper (fun X => scale (v X) Q) (fun X => population X/2) markedLoss := by
  let K := 2*(chenConst Q/Q.totient)
  have hc : 0 < chenConst Q := twinConst_pos.trans_le (twinConst_le_chenConst Q)
  have hφ : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hK : 0 < K := by dsimp [K]; positivity
  have hB (X : ℕ) : 0 ≤ directWindowScale (v X) := by unfold directWindowScale; positivity
  have hfixed (s : ℝ) (hs : 5 ≤ s) (hu : s < 100/19) :
      Upper (fun X => directWindowScale (v X)) population (directDensity Q * markedProfile s) := by
    intro ε hε
    let c := directDensity Q*markedProfile s
    let ρ := ε/(2*(|c|+1))
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hbudget : ρ*(|c|+1)=ε/2 := by dsimp [ρ]; field_simp [show |c|+1 ≠ 0 by positivity]
    have hb' : c*ρ ≤ ε/2 := by nlinarith [mul_le_mul_of_nonneg_left (le_abs_self c) hρ.le]
    filter_upwards [hsum s hs hu ρ hρ (ε/2) (half_pos hε)] with X hX
    apply hX.trans (mul_le_mul_of_nonneg_right _ (hB X))
    dsimp only [c] at hb'
    nlinarith
  have he := marked_endpoint_of_fixed hB hfixed
  have hi : markedProfile (100/19) = ∫ t in (19/200:ℝ)..(5/16),
      upperLinearSieveFunction ((1/2-t)/(19/200))/t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [show (100/19:ℝ)-t/(19/200)=(1/2-t)/(19/200) by ring]
  have cert := marked_profile_certificate Q hQ
  rw [← hi] at cert
  intro ε hε
  filter_upwards [he (2*ε*K) (by positivity)] with X hX
  have sc : scale (v X) Q = K*directWindowScale (v X) := by
    unfold scale K directWindowScale
    rw [chenConst_div_totient_eq Q hQ]
    ring
  rw [sc]
  calc
    _ ≤ ((directDensity Q * markedProfile (100/19) + 2*ε*K)*directWindowScale (v X))/2 := by linarith
    _ = (directDensity Q/2*markedProfile (100/19) + ε*K)*directWindowScale (v X) := by ring
    _ ≤ (K*markedLoss + ε*K)*directWindowScale (v X) := by
      exact mul_le_mul_of_nonneg_right (add_le_add_left cert _) (hB X)
    _ = _ := by ring

end SGDirectRosser

#print axioms SGDirectRosser.marked_window_of_slack

namespace SGDirectRosser

open Filter Real SophieGermain

/-- The marked half-incidence upper estimate has its certified coefficient on
all inverse-logarithmic windows and each fixed admissible residue class. -/
theorem original_marked_window_upper (v : (X : ℕ) → Window X) (j : ℕ) (hv : InverseLogWindows v j)
    {Q c : ℕ} (hQ : 0<Q) (he : 2 ∣ Q) (hc : c.Coprime Q) (hcl : c<Q)
    (hadm : (2*c+1).Coprime Q) :
    Upper (fun X => scale (v X) Q) (fun X => ((counts (v X) Q c).marked:ℝ)/2) markedLoss :=
  marked_window_of_slack v hQ (fun X => ((counts (v X) Q c).marked:ℝ))
    (fun s hs hs' ρ hρ => marked_window_slack v j hv hQ he hc hcl hadm s ρ hs hs' hρ)

/-- The positive lower estimate before subtracting triple correction terms
has the difference of the two certified coefficients. -/
theorem original_rough_sub_half_marked_lower (v : (X : ℕ) → Window X) (j : ℕ)
    (hv : InverseLogWindows v j) {Q c : ℕ} (hQ : 0<Q) (he : 2 ∣ Q)
    (hc : c.Coprime Q) (hcl : c<Q) (hadm : (2*c+1).Coprime Q) :
    Lower (fun X => scale (v X) Q)
      (fun X => ((counts (v X) Q c).rough:ℝ)-((counts (v X) Q c).marked:ℝ)/2)
      (sieveBase-markedLoss) := by
  intro ε hε
  filter_upwards [original_rough_window_lower v j hv hQ he hc hcl hadm _ (half_pos hε),
    original_marked_window_upper v j hv hQ he hc hcl hadm _ (half_pos hε)] with X hr hm
  linarith only [hr,hm]

/-- The two remaining analytic inputs to the W lower estimate both concern
triples. The rough and marked estimates are discharged in the theorem. -/
theorem original_window_W_lower_of_two_uppers (v : (X : ℕ) → Window X) (j : ℕ)
    (hv : InverseLogWindows v j) {Q c : ℕ} (hQ : 0<Q) (he : 2 ∣ Q)
    (hc : c.Coprime Q) (hcl : c<Q) (hadm : (2*c+1).Coprime Q)
    (hone : Upper (fun X => scale (v X) Q) (fun X => ((counts (v X) Q c).tripleOne:ℝ)/2) oneLoss)
    (hzero : Upper (fun X => scale (v X) Q) (fun X => ((counts (v X) Q c).tripleZero:ℝ)) zeroLoss) :
    Lower (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).W) lowerCoeff :=
  original_window_W_lower_of_three_uppers v j hv hQ he hc hcl hadm
    (original_marked_window_upper v j hv hQ he hc hcl hadm) hone hzero

end SGDirectRosser

#print axioms SGDirectRosser.original_marked_window_upper
#print axioms SGDirectRosser.original_rough_sub_half_marked_lower
#print axioms SGDirectRosser.original_window_W_lower_of_two_uppers

namespace SGDirectRosser

open SophieGermain Finset Filter Real Chen Chen.LinearSieve
open scoped Topology

private theorem upper_original_with_slack (v : (X : ℕ) → Window X) (j : ℕ) (hv : InverseLogWindows v j)
    (Q c : ℕ) (hQ : 0 < Q) (he : 2 ∣ Q) (hc : c.Coprime Q) (hcl : c < Q) (hadm : (2*c+1).Coprime Q)
    (s ρ : ℝ) (hs : 1 < s) (hs' : s < 100/19) (hρ : 0 < ρ) :
    Upper (fun X => directWindowScale (v X)) (fun X => ((counts (v X) Q c).rough : ℝ))
      (directDensity Q * (upperLinearSieveFunction s+ρ)) := by
  obtain ⟨d,_,hd,_,hwin⟩ := hv
  obtain ⟨B,C,hB,hC,hbv⟩ := direct_count_bounds_bv (j+4 : ℕ) (by positivity)
  have hV := (product_log_cap Q hQ.ne').div_const (Q.totient : ℝ)
  have hV' : Tendsto (fun X : ℕ => primeSieveProduct Q (roughCutoff X)*log X/Q.totient) atTop
      (𝓝 (directDensity Q)) := by
    have h := hV.div log_cap_ratio one_ne_zero
    simp only [div_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with X hx
    have hl : log (X:ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1<X by omega))).ne'
    have hcap : log (cap X:ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < cap X by unfold cap; omega))).ne'
    change (primeSieveProduct Q (roughCutoff X)*log (cap X)/Q.totient)/(log (cap X)/log X) = _
    field_simp
  have hzero : Tendsto (fun X : ℕ => (C/d)/(log X)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (α:=ℝ) (by decide : 3 ≠ 0)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have heff := (((hV'.mul_const (upperLinearSieveFunction s+ρ)).add hzero).mul (log_cap_ratio.pow 2))
  simp only [add_zero,one_pow,mul_one] at heff
  intro ε hε
  have hupper := heff.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε))
  have hs0 : 0 < s := by linarith
  have hip := eventually_rosser_upper_polynomial_compact s s ρ hs le_rfl hρ
  filter_upwards [hupper,hbv,hwin,
    (parameterLevel_top s hs0).eventually hip,parameterLevel_bv Q hQ s B hs0 hs' hB.le,
    (parameterLevel_top s hs0).eventually (eventually_gt_atTop 1), cutoff_top.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (2:ℕ)] with X hu hb hw hp hD hL hz hx
  let W : ℝ := ((v X).hi-(v X).lo : ℕ)
  let R : ℝ := (counts (v X) Q c).rough
  let V := primeSieveProduct Q (roughCutoff X)
  let F := upperLinearSieveFunction s+ρ
  let ℓ := log (cap X:ℝ)
  let lx := log (X:ℝ)
  have hx0 : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have hlx : 0 < lx := log_pos (by exact_mod_cast (show 1<X by omega))
  have hℓ : 0 < ℓ := log_pos (by exact_mod_cast (show 1 < cap X by unfold cap; omega))
  have hφ : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have wid : d*(X:ℝ)/lx^j ≤ W := hw.1
  have hw0 : 0 < W := lt_of_lt_of_le (by positivity) wid
  have hwrec : 1/W ≤ lx^j/(d*X) := by
    rw [div_le_div_iff₀ hw0 (mul_pos hd hx0),one_mul,mul_comm _ W]
    exact (div_le_iff₀ (pow_pos hlx j)).mp wid
  have hpz := directPrimes_spec Q (roughCutoff X)
  have hpar := parameterLevel_exact (X:=X) (by omega : 1 ≤ roughCutoff X) s
  have hpoly := hp _ hz hpar.ge hpar.le _ hpz.1 hpz.2.1
  rw [hpar,direct_product] at hpoly
  have h := (hb Q c (v X).lo (v X).hi ⌈parameterLevel X s⌉₊ (roughCutoff X) hQ he hc (v X).left
    (v X).ordered (v X).right hD (parameterLevel X s) hL (Nat.le_ceil _)).2
  rw [rpow_natCast] at h
  have hlog : lx ≤ log ((v X).lo:ℝ) := log_le_log hx0 (by exact_mod_cast (v X).left)
  have hsub : rows (v X) Q c ⊆ rawRoughRows (v X) Q c := by
    intro p hp
    obtain ⟨hi, hpr, hm, _, hf⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hi,hpr,hm,hf⟩
  have hcnt : R ≤ (siftedRows (v X).lo (v X).hi Q c (directPrimes Q (roughCutoff X))).card := by
    rw [direct_rows_eq_raw (v X) Q c hcl hadm]
    change (((rows (v X) Q c).card : ℕ) : ℝ) ≤ _
    exact_mod_cast card_le_card hsub
  have hm : lx*R ≤ W/Q.totient*(V*F)+C*X/lx^(j+4) :=
    ((mul_le_mul hlog hcnt (by dsimp only [R]; positivity) (hlx.le.trans hlog)).trans h).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hpoly (div_nonneg hw0.le hφ.le)) _)
  have herr : (C*X/lx^(j+4))*lx/W ≤ (C/d)/lx^3 := by
    calc
      _ = (C*X/lx^(j+4)*lx)*(1/W) := by ring
      _ ≤ (C*X/lx^(j+4)*lx)*(lx^j/(d*X)) := by gcongr
      _ = _ := by rw [pow_add]; field_simp
  have hnorm : R*lx^2/W ≤ V*lx/Q.totient*F+(C/d)/lx^3 := by
    calc
      _ = (lx*R)*lx/W := by ring
      _ ≤ (W/Q.totient*(V*F)+C*X/lx^(j+4))*lx/W := by gcongr
      _ = V*lx/Q.totient*F+(C*X/lx^(j+4))*lx/W := by field_simp
      _ ≤ _ := by linarith only [herr]
  let A := directDensity Q*(upperLinearSieveFunction s+ρ)
  change (V*lx/Q.totient*F+(C/d)/lx^3)*(ℓ/lx)^2 < A+ε at hu
  change R ≤ (A+ε)*(W/ℓ^2)
  have hfinal : R*ℓ^2/W ≤ A+ε := by
    calc
      _ = (R*lx^2/W)*(ℓ/lx)^2 := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)).trans hu.le
  calc
    _ = (R*ℓ^2/W)*(W/ℓ^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hfinal (by positivity)


/-- Every fixed upper Rosser parameter below the available BV level bounds
the original squarefree rough rows on inverse-log windows. -/
theorem original_rough_window_upper_at (v : (X : ℕ) → Window X) (j : ℕ) (hv : InverseLogWindows v j)
    {Q c : ℕ} (hQ : 0 < Q) (he : 2 ∣ Q) (hc : c.Coprime Q) (hcl : c < Q)
    (hadm : (2*c+1).Coprime Q) {s : ℝ} (hs : 1 < s) (hs' : s < 100/19) :
    Upper (fun X => scale (v X) Q) (fun X => ((counts (v X) Q c).rough : ℝ))
      (exp (-eulerMascheroniConstant) * upperLinearSieveFunction s / (19/200)) := by
  let K := 2*(chenConst Q / Q.totient)
  have hcc : 0 < chenConst Q := twinConst_pos.trans_le (twinConst_le_chenConst Q)
  have hφ : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hK : 0 < K := by dsimp [K]; positivity
  have hD := directDensity_pos Q hQ
  intro ε hε
  let ρ := ε*K/(2*directDensity Q)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have heps : 0 < ε*K/2 := by positivity
  filter_upwards [upper_original_with_slack v j hv Q c hQ he hc hcl hadm s ρ hs hs' hρ (ε*K/2) heps] with X hh
  have hscale : scale (v X) Q = K * directWindowScale (v X) := by
    unfold scale K directWindowScale
    rw [chenConst_div_totient_eq Q hQ]
    ring
  have hδ : directDensity Q*ρ = ε*K/2 := by dsimp [ρ]; field_simp
  have hcoeff : directDensity Q*upperLinearSieveFunction s =
      exp (-eulerMascheroniConstant)*upperLinearSieveFunction s/(19/200)*K := by
    unfold directDensity K
    ring
  rw [hscale,← mul_assoc]
  have heq : directDensity Q*(upperLinearSieveFunction s+ρ)+ε*K/2 =
      (exp (-eulerMascheroniConstant)*upperLinearSieveFunction s/(19/200)+ε)*K := by
    rw [mul_add,hδ,hcoeff]; ring
  rwa [← heq]

/-- The initial calibrated upper profile at parameter three supplies the numerical
coefficient 400/57 for the original lower-cutoff population. -/
theorem original_rough_window_upper_three (v : (X : ℕ) → Window X) (j : ℕ) (hv : InverseLogWindows v j)
    {Q c : ℕ} (hQ : 0 < Q) (he : 2 ∣ Q) (hc : c.Coprime Q) (hcl : c < Q)
    (hadm : (2*c+1).Coprime Q) :
    Upper (fun X => scale (v X) Q) (fun X => ((counts (v X) Q c).rough : ℝ)) (400/57) := by
  have h := original_rough_window_upper_at v j hv hQ he hc hcl hadm (s:=3) (by norm_num) (by norm_num)
  rw [upperLinearSieveFunction_initial_calibrated 3 (by norm_num) le_rfl, exp_neg] at h
  convert h using 1
  field_simp
  ring

end SGDirectRosser

#print axioms SGDirectRosser.original_rough_window_upper_at
#print axioms SGDirectRosser.original_rough_window_upper_three

namespace SGDirectRosser

open Filter Finset SophieGermain Real

private theorem middle_mark_pos {X p Q c : ℕ} {v : Window X}
    (hp : p ∈ middleFactorRows v Q c) : 0 < marks X p := by
  obtain ⟨_,r,hr,_,hsmall⟩ := mem_filter.mp hp
  have hrp := Nat.prime_of_mem_primeFactorsList (show r ∈ (companion p).primeFactorsList from hr)
  have hm : r^16 < (cap X)^5 := calc
    r^16 ≤ r^30 := Nat.pow_le_pow_right hrp.pos (by decide)
    _ = (r^6)^5 := by rw [← pow_mul]
    _ ≤ X^5 := Nat.pow_le_pow_left hsmall 5
    _ < (cap X)^5 := Nat.pow_lt_pow_left (by unfold cap; omega) (by decide)
  have hmem : r ∈ (factors p).filter (fun r => decide (r^16 < (cap X)^5)) := by
    simp only [List.mem_filter,decide_eq_true_eq]; exact ⟨hr,hm⟩
  exact List.length_pos_of_mem hmem

/-- All genuine rows and all two-factor rows with no marked factor survive
the sixth-root sieve. Their two contributions are disjoint. -/
theorem prime_add_unmarked_semiprime_le_sixth {X : ℕ} (v : Window X) (Q c : ℕ)
    (hadm : (2*c+1).Coprime Q) :
    (counts v Q c).prime + (counts v Q c).semiB ≤ (sixthRootRows v Q c).card := by
  classical
  change (∑ p ∈ rows v Q c, if (factors p).length = 1 then 1 else 0) +
    (∑ p ∈ rows v Q c, if (factors p).length = 2 ∧ marks X p = 0 then 1 else 0) ≤ _
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ p ∈ rows v Q c, if p ∈ sixthRootRows v Q c then 1 else 0 := by
      apply sum_le_sum
      intro p hp
      by_cases h : p ∈ sixthRootRows v Q c
      · rw [if_pos h]; split_ifs <;> omega
      · have hm : p ∈ middleFactorRows v Q c := by
          rw [middleFactorRows_eq_sdiff _ Q c hadm]; exact mem_sdiff.mpr ⟨hp,h⟩
        have hp' := middleFactorRows_composite v hm
        have h1 : (factors p).length ≠ 1 := fun hlen => hp' (singleton_iff_prime.mp hlen)
        have h2 : ¬((factors p).length = 2 ∧ marks X p = 0) := by
          have hpos := middle_mark_pos hm; omega
        simp [h,h1,h2]
    _ = (rows v Q c ∩ sixthRootRows v Q c).card := by simp
    _ ≤ _ := card_le_card inter_subset_right

/-- The two constituent weights of W are controlled at different cutoffs. -/
theorem twice_weight_le_rough_and_sixth {X : ℕ} (v : Window X) (Q c : ℕ)
    (hadm : (2*c+1).Coprime Q) :
    2*(counts v Q c).W ≤ (counts v Q c).rough + ((sixthRootRows v Q c).card : ℝ) := by
  have hA : (counts v Q c).prime + (counts v Q c).semiA ≤ (counts v Q c).rough := by
    change (∑ p ∈ rows v Q c, if (factors p).length = 1 then 1 else 0) +
      (∑ p ∈ rows v Q c, if (factors p).length = 2 then 1 else 0) ≤ (rows v Q c).card
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _p ∈ rows v Q c, 1 := by apply sum_le_sum; intro p hp; split_ifs <;> omega
      _ = _ := by simp
  have ha : ((counts v Q c).prime : ℝ) + (counts v Q c).semiA ≤ (counts v Q c).rough := by exact_mod_cast hA
  have hb : ((counts v Q c).prime : ℝ) + (counts v Q c).semiB ≤ (sixthRootRows v Q c).card := by
    exact_mod_cast prime_add_unmarked_semiprime_le_sixth v Q c hadm
  linarith only [ha,hb,weighted_complement (counts v Q c)]

theorem weighted_upper_from_rough_and_sixth (v : (X : ℕ) → Window X) (Q c : ℕ)
    (hadm : (2*c+1).Coprime Q)
    (hlow : Upper (fun X => scale (v X) Q) (fun X => ((counts (v X) Q c).rough : ℝ)) (400/57))
    (hhigh : Upper (fun X => scale (v X) Q) (fun X => ((sixthRootRows (v X) Q c).card : ℝ)) 4) :
    Upper (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).W) (314/57) ∧
      Upper (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).Ew) (314/57) := by
  have hW : Upper (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).W) (314/57) := by
    intro ε hε
    filter_upwards [hlow ε hε,hhigh ε hε] with X h1 h2
    linarith only [twice_weight_le_rough_and_sixth (v X) Q c hadm,h1,h2]
  refine ⟨hW,?_⟩
  intro ε hε
  filter_upwards [hW ε hε] with X hX
  exact (SGTwoSurvives.weight_order (v X) Q c).2.1.trans hX

theorem weighted_upper_strict_improvement : (314/57 : ℝ) < upperCoeff := by
  unfold upperCoeff
  rw [← log_mul (by norm_num : (181:ℝ)/19 ≠ 0) (by norm_num : (11:ℝ)/5 ≠ 0)]
  have h := log_le_log (by norm_num : (0:ℝ)<2^4) (by norm_num : (2:ℝ)^4 ≤ 181/19*(11/5))
  rw [log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,log_two_gt_d9]

end SGDirectRosser

#print axioms SGDirectRosser.twice_weight_le_rough_and_sixth
#print axioms SGDirectRosser.weighted_upper_from_rough_and_sixth
#print axioms SGDirectRosser.weighted_upper_strict_improvement

namespace SGDirectRosser

open Filter Real SophieGermain

/-- The original weighted count and its semiprime part both admit the sharper
upper coefficient 314/57 on every inverse-logarithmic window family. -/
theorem original_weighted_window_upper (v : (X : ℕ) → Window X) (j : ℕ)
    (hv : InverseLogWindows v j) {Q c : ℕ} (hQ : 0<Q) (he : 2 ∣ Q)
    (hc : c.Coprime Q) (hcl : c<Q) (hadm : (2*c+1).Coprime Q) :
    Upper (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).W) (314/57) ∧
      Upper (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).Ew) (314/57) :=
  weighted_upper_from_rough_and_sixth v Q c hadm
    (original_rough_window_upper_three v j hv hQ he hc hcl hadm)
    (original_sixth_root_window_upper v j hv hQ he hc)

/-- The upper estimate with the project's requested coefficient follows from
the stronger unconditional bound. -/
theorem original_Ew_window_upper (v : (X : ℕ) → Window X) (j : ℕ)
    (hv : InverseLogWindows v j) {Q c : ℕ} (hQ : 0<Q) (he : 2 ∣ Q)
    (hc : c.Coprime Q) (hcl : c<Q) (hadm : (2*c+1).Coprime Q) :
    Upper (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).Ew) upperCoeff :=
  (original_weighted_window_upper v j hv hQ he hc hcl hadm).2.weaken
    weighted_upper_strict_improvement.le (fun X => scale_nonneg (v X) Q)

end SGDirectRosser

#print axioms SGDirectRosser.original_weighted_window_upper
#print axioms SGDirectRosser.original_Ew_window_upper
