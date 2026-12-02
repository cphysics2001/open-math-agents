import TripleMass
import TripleEstimates
import ChenTheorem.Lemma9.BombieriVinogradov.FinalEstimate
import ChenTheorem.Lemma9.BombieriVinogradov.PrimeWeights
import Mathlib.Tactic

namespace SGTriplePrimeCharacter

open Finset Filter Real Chen Chen.BombieriVinogradov

/-- The logarithmically weighted character sum over primes alone. -/
noncomputable def primeTheta {q : ℕ} (x : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ Nat.primesLE x, (log p : ℂ) * χ p

theorem prime_power_error {q x : ℕ} (hx : 1 ≤ x) (χ : DirichletCharacter ℂ q) :
    ‖twistedPsi x χ - primeTheta x χ‖ ≤ 2 * sqrt x * log x := by
  have hglobal : Chebyshev.psi x - Chebyshev.theta x =
      ∑ n ∈ Icc 1 x, if ¬n.Prime then ArithmeticFunction.vonMangoldt n else 0 := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
    congr 1
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le (by exact_mod_cast hx))
  rw [hglobal, twistedPsi, primeTheta, Nat.primesLE_eq_filter_Icc_one, sum_filter, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  by_cases hn : n.Prime
  · simp [hn, ArithmeticFunction.vonMangoldt_apply_prime hn]
  · simp only [hn, if_false, sub_zero, not_false_eq_true, if_true, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (DirichletCharacter.norm_le_one _ _)

theorem theta_small_conductor (K R : ℕ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      2 ≤ q → (q:ℝ) ≤ log (x:ℝ)^R → χ.IsPrimitive → ‖primeTheta x χ‖ ≤ C*x/log (x:ℝ)^K := by
  obtain ⟨C,hC,hψ⟩ := norm_twistedPsi_smallConductor_bound primitive_zero_free_region K R hR
  refine ⟨C+1, by positivity, ?_⟩
  filter_upwards [hψ, eventually_ge_atTop (2:ℕ),
    eventually_const_mul_log_pow_le_rpow 2 (K+1) (show (0:ℝ)<1/2 by norm_num)] with x hx hx2 hab
  intro q _ χ hq hqR hp
  have hL : 0 < log (x:ℝ) := log_pos (by exact_mod_cast (show 1<x by omega))
  have he : 2 * sqrt x * log x ≤ (x:ℝ)/log x^K := by
    apply (le_div_iff₀ (pow_pos hL K)).mpr
    rw [← sqrt_eq_rpow] at hab
    calc
      _ = sqrt x * (2 * log x ^ (K+1)) := by rw [pow_succ]; ring
      _ ≤ sqrt x * sqrt x := mul_le_mul_of_nonneg_left hab (sqrt_nonneg _)
      _ = _ := mul_self_sqrt (by positivity)
  have h := norm_sub_le (twistedPsi x χ) (twistedPsi x χ - primeTheta x χ)
  rw [sub_sub_cancel] at h
  exact h.trans ((add_le_add (hx q χ hq hqR hp) ((prime_power_error (by omega) χ).trans he)).trans_eq (by ring))

private theorem theta_trivial {q : ℕ} (y : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖primeTheta y χ‖ ≤ Chebyshev.theta y := by
  rw [primeTheta, Chebyshev.theta_eq_sum_primesLE_log]
  apply (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro p hp
  have hl := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
  exact mul_le_of_le_one_right hl (DirichletCharacter.norm_le_one _ _)

/-- The log-weighted estimate holds for every prefix at a common ambient scale. -/
theorem theta_uniform_prefix (K R : ℕ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      2 ≤ q → (q:ℝ) ≤ log (x:ℝ)^R → χ.IsPrimitive →
      ∀ y ≤ x, ‖primeTheta y χ‖ ≤ C*x/log (x:ℝ)^K := by
  obtain ⟨C,hC,he⟩ := theta_small_conductor K (2*R) (by omega)
  have hlog : ∀ᶠ y : ℕ in atTop, 2 ≤ log (y:ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and hlog)
  refine ⟨C*2^K+1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max (N^2) 2),
    eventually_const_mul_log_pow_le_rpow (log 4) K (show (0:ℝ)<1/2 by norm_num)] with x hx hab
  intro q _ χ hq hqR hχ y hy
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hL : 0 < log (x:ℝ) := log_pos (by exact_mod_cast (show 1<x by omega))
  have hpow : 0 < log (x:ℝ)^K := pow_pos hL K
  by_cases hxy : x ≤ y^2
  · have hNy : N ≤ y := by
      by_contra! hn
      exact (Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)).not_ge (((le_max_left _ _).trans hx).trans hxy)
    obtain ⟨hySW,hyL⟩ := hN y hNy
    have hypos : 0 < log (y:ℝ) := by linarith
    have hlogxy := log_le_log (show (0:ℝ)<x by positivity)
      (show (x:ℝ) ≤ (y:ℝ)^2 by exact_mod_cast hxy)
    rw [log_pow] at hlogxy
    norm_num only [Nat.cast_ofNat] at hlogxy
    have hmod : (q:ℝ) ≤ log (y:ℝ)^(2*R) := by
      rw [pow_mul]
      exact hqR.trans (pow_le_pow_left₀ hL.le (by nlinarith) R)
    have hratio : log (x:ℝ)^K ≤ 2^K * log (y:ℝ)^K := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hL.le hlogxy K
    refine (hySW q χ hq hmod hχ).trans ?_
    apply (div_le_div_iff₀ (pow_pos hypos K) hpow).mpr
    have hyx : (y:ℝ) ≤ x := by exact_mod_cast hy
    calc
      _ ≤ (C*(x:ℝ)) * (2^K * log (y:ℝ)^K) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hyx hC.le) hratio hpow.le (by positivity)
      _ ≤ _ := by have := pow_nonneg hypos.le K; nlinarith
  · have hyroot : (y:ℝ) ≤ sqrt x := le_sqrt_of_sq_le (by exact_mod_cast (le_of_not_ge hxy))
    rw [← sqrt_eq_rpow] at hab
    refine (theta_trivial y χ).trans ((Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg y)).trans ?_)
    apply (le_div_iff₀ hpow).mpr
    calc
      _ = (log 4 * log x^K) * (y:ℝ) := by ring
      _ ≤ sqrt x * sqrt x := mul_le_mul hab hyroot (by positivity) (sqrt_nonneg _)
      _ = (x:ℝ) := mul_self_sqrt (by positivity)
      _ ≤ _ := by nlinarith [show 0 ≤ (C*2^K)*(x:ℝ) by positivity]

/-- Finite Abel summation for a decreasing nonnegative real weight on complex
coefficients; the factor is the initial weight. -/
private theorem abel_prefix {x : ℕ} (w : ℕ → ℝ) (g : ℕ → ℂ) (M : ℝ)
    (hw : Antitone w) (hwpos : ∀ n, 0 ≤ w n)
    (hg : ∀ n ≤ x, ‖∑ i ∈ range (n+1), g i‖ ≤ M) :
    ‖∑ i ∈ range (x+1), w i • g i‖ ≤ w 0 * M := by
  rw [sum_range_by_parts, Nat.add_sub_cancel]
  refine (norm_sub_le _ _).trans ?_
  have htop : ‖w x • ∑ i ∈ range (x+1), g i‖ ≤ w x * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hwpos x)]
    exact mul_le_mul_of_nonneg_left (hg x le_rfl) (hwpos x)
  have hsum : ‖∑ i ∈ range x, (w (i+1)-w i) • ∑ k ∈ range (i+1), g k‖ ≤
      ∑ i ∈ range x, (w i-w (i+1))*M := by
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro i hi
    have hdiff := hw (Nat.le_succ i)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hdiff), neg_sub]
    exact mul_le_mul_of_nonneg_left (hg i (mem_range.mp hi).le) (sub_nonneg.mpr hdiff)
  refine (add_le_add htop hsum).trans_eq ?_
  have htel : (∑ i ∈ range x, (w i-w (i+1))) = w 0 - w x := by
    simpa only [neg_sub_neg] using (sum_range_sub (fun i => - w i) x)
  rw [← sum_mul, htel]
  ring

/-- Removing the log from the character-weighted primes costs only the fixed
factor 1/log 2 under a uniform bound for the weighted prefixes. -/
theorem unweight_prefix {q x : ℕ} (χ : DirichletCharacter ℂ q) {M : ℝ}
    (hθ : ∀ y ≤ x, ‖primeTheta y χ‖ ≤ M) :
    ‖∑ p ∈ Nat.primesLE x, χ p‖ ≤ (log 2)⁻¹ * M := by
  let w (i : ℕ) : ℝ := (log (max 2 i : ℕ))⁻¹
  let g (i : ℕ) : ℂ := if i.Prime then (log i : ℂ)*χ i else 0
  have hlog (i : ℕ) : 0 < log (max 2 i : ℕ) :=
    log_pos (by exact_mod_cast (show 1 < max 2 i from (by omega)))
  have hanti : Antitone w := by
    intro i j hij
    apply inv_anti₀ (hlog i)
    exact log_le_log (by positivity) (by exact_mod_cast max_le_max_left 2 hij)
  have hs : ∀ n, (∑ i ∈ range (n+1), g i) = primeTheta n χ := by
    intro n
    rw [primeTheta, Nat.primesLE_eq_filter_range, sum_filter]
  have H := abel_prefix w g M hanti (fun n => (inv_pos.mpr (hlog n)).le)
    (fun n hn => (hs n).symm ▸ hθ n hn)
  have heq : (∑ p ∈ Nat.primesLE x, χ p) = ∑ i ∈ range (x+1), w i • g i := by
    rw [Nat.primesLE_eq_filter_range, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hp : i.Prime
    · have hi := log_pos (show (1:ℝ) < i by exact_mod_cast hp.one_lt)
      simp only [if_pos hp, w, g, max_eq_right hp.two_le, Complex.real_smul,
        Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hi.ne'), one_mul]
    · simp [hp,g]
  rw [heq]
  simpa [w] using H

/-- Ordinary prime-character sums have arbitrary power-log saving uniformly
over all prefixes up to x and primitive conductors between 2 and (log x)^R. -/
theorem prime_uniform_prefix (K R : ℕ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      2 ≤ q → (q:ℝ) ≤ log (x:ℝ)^R → χ.IsPrimitive →
      ∀ y ≤ x, ‖∑ p ∈ Nat.primesLE y, χ p‖ ≤ C*x/log (x:ℝ)^K := by
  obtain ⟨C,hC,h⟩ := theta_uniform_prefix K R hR
  refine ⟨(log 2)⁻¹*C, by positivity, ?_⟩
  filter_upwards [h] with x hx
  intro q _ χ hq hqR hp y hy
  exact (unweight_prefix χ (fun t ht => hx q χ hq hqR hp t (ht.trans hy))).trans_eq (by ring)

end SGTriplePrimeCharacter

#print axioms SGTriplePrimeCharacter.prime_power_error
#print axioms SGTriplePrimeCharacter.theta_small_conductor
#print axioms SGTriplePrimeCharacter.theta_uniform_prefix
#print axioms SGTriplePrimeCharacter.unweight_prefix
#print axioms SGTriplePrimeCharacter.prime_uniform_prefix

namespace SGTripleSmall

open Finset SophieGermain SGDirectRosser SGTripleDistribution

private theorem sorted_list {r t u : ℕ} (hr : r.Prime) (ht : t.Prime) (hu : u.Prime)
    (hrt : r<t) (htu : t<u) : (r*t*u).primeFactorsList = [r,t,u] := by
  have h := Nat.primeFactorsList_unique (n:=r*t*u) (l:=[r,t,u])
    (by simp [Nat.mul_assoc]) (by simp [hr,ht,hu])
  exact h.symm.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise
    (by simp [hrt.le,htu.le,(hrt.trans htu).le])

private theorem product_mem {X r t u : ℕ} {v : Window X} {one : Bool}
    (hw : u ∈ thirdPrimeRows v 1 0 one r t) :
    r*t*u ∈ raw v (if one then 1 else 0) := by
  classical
  obtain ⟨hi,hr,ht,hu,hrt,htu,hreg,hm⟩ := mem_filter.mp hw
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
  have hrt0 := Nat.mul_pos hr.pos ht.pos
  have hlo' := (Nat.div_lt_iff_lt_mul hrt0).mp hlo
  have hhi' := (Nat.le_div_iff_mul_le hrt0).mp hhi
  rw [mul_comm u] at hlo' hhi'
  have hf := sorted_list hr ht hu hrt htu
  obtain ⟨hrough,hmark⟩ := hreg
  have htR := hrough.trans (Nat.pow_le_pow_left hrt.le 200)
  have huR := htR.trans (Nat.pow_le_pow_left htu.le 200)
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo',hhi'⟩,hm,?_⟩
  cases one
  · have h₁ : (cap X)^5≤r^16 := hmark
    have h₂ := h₁.trans (Nat.pow_le_pow_left hrt.le 16)
    have h₃ := h₂.trans (Nat.pow_le_pow_left htu.le 16)
    simp [FactorsAt,hf,hrt.ne,htu.ne,(hrt.trans htu).ne,hrough,htR,huR,
      not_lt.mpr h₁,not_lt.mpr h₂,not_lt.mpr h₃]
  · have hh : r^16 < (cap X)^5 ∧ (cap X)^5 ≤ t^16 := hmark
    have h₃ := hh.2.trans (Nat.pow_le_pow_left htu.le 16)
    simp [FactorsAt,hf,hrt.ne,htu.ne,(hrt.trans htu).ne,hrough,htR,huR,
      hh.1,not_lt.mpr hh.2,not_lt.mpr h₃]

/-- Exact character-sum decomposition for the zero- and one-mark populations,
including the ordering boundary and both ends of the true product window. -/
theorem raw_character_sum {X q : ℕ} (v : Window X) (one : Bool) (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ raw v (if one then 1 else 0), χ n) =
      ∑ r ∈ range (cap X+1), ∑ t ∈ range (cap X+1),
        χ (r*t:ℕ) * ∑ u ∈ thirdPrimeRows v 1 0 one r t, χ u := by
  classical
  let S := range (cap X+1) ×ˢ range (cap X+1)
  let T := S.sigma fun p => thirdPrimeRows v 1 0 one p.1 p.2
  let prod (z : Σ _ : ℕ × ℕ, ℕ) := z.1.1*z.1.2*z.2
  have hin : Set.InjOn prod (T : Set (Σ _ : ℕ × ℕ, ℕ)) := by
    rintro ⟨⟨r,t⟩,u⟩ h ⟨⟨s,w⟩,z⟩ h' he
    obtain ⟨_,hr,ht,hu,hrt,htu,_⟩ := mem_filter.mp (mem_sigma.mp h).2
    obtain ⟨_,hs,hw,hz,hsw,hwz,_⟩ := mem_filter.mp (mem_sigma.mp h').2
    have he' := (sorted_list hr ht hu hrt htu).symm.trans
      ((congrArg Nat.primeFactorsList he).trans (sorted_list hs hw hz hsw hwz))
    obtain ⟨rfl,rfl,rfl⟩ : r=s ∧ t=w ∧ u=z := by simpa using he'
    rfl
  have heq : T.image prod = raw v (if one then 1 else 0) := by
    apply eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
      exact product_mem (mem_sigma.mp hz).2
    · rw [card_image_of_injOn hin,raw_card_sum_third]
      dsimp only [T,S]
      rw [card_sigma,sum_product]
  rw [← heq,sum_image hin]
  dsimp only [T,S,prod]
  rw [sum_sigma,sum_product]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro t _
  simp only [mul_sum,Nat.cast_mul,map_mul]

noncomputable def primePrefix {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) : ℂ :=
  ∑ n ∈ range (Y+1), if n.Prime then χ n else 0

theorem primePrefix_eq_primesLE {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) :
    primePrefix χ Y = ∑ n ∈ Nat.primesLE Y, χ n := by
  simp only [primePrefix,Nat.primesLE,Nat.primesBelow,sum_filter]

private theorem fiber_prefix {X q r t : ℕ} {v : Window X} {one : Bool}
    (hn : (thirdPrimeRows v 1 0 one r t).Nonempty) (χ : DirichletCharacter ℂ q) :
    (∑ u ∈ thirdPrimeRows v 1 0 one r t, χ u) =
      primePrefix χ ((2*v.hi+1)/(r*t)) - primePrefix χ (max t ((2*v.lo+1)/(r*t))) := by
  classical
  obtain ⟨a,ha,hcop,heq⟩ := thirdPrimeRows_eq_prime_progression v one (by decide : 0<1)
    (by decide : (2*0+1).Coprime 1) hn
  obtain ⟨u,hu⟩ := hn
  obtain ⟨hi,_,ht,_,_,htu,_⟩ := mem_filter.mp hu
  have hleft := (mem_Ioc.mp hi).1
  have hright := (mem_Ioc.mp hi).2
  have hLH := (max_lt_iff.mpr ⟨htu,hleft⟩).le.trans hright
  have ha' : a=1 := by
    have hnz : a≠0 := by rintro rfl; norm_num at hcop
    omega
  subst a
  rw [heq]
  have hf : (Ioc (max t ((2*v.lo+1)/(r*t))) ((2*v.hi+1)/(r*t))).filter
      (fun n => n.Prime ∧ n ≡ 1 [MOD 2*1]) =
      (Ioc (max t ((2*v.lo+1)/(r*t))) ((2*v.hi+1)/(r*t))).filter Nat.Prime := by
    apply filter_congr
    intro n h
    refine ⟨And.left, fun hp => ⟨hp,?_⟩⟩
    have hh := (le_max_left t ((2*v.lo+1)/(r*t))).trans_lt (mem_Ioc.mp h).1
    have htwo := ht.two_le
    exact hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  rw [hf,sum_filter]
  unfold primePrefix
  rw [← sum_Ico_eq_sub _ (Nat.succ_le_succ hLH)]
  congr 1
  ext n
  simp only [mem_Ioc,mem_Ico]
  omega

/-- Any bound E on the absolute prime-character prefix at occupied endpoints
gives this bound for the character sum on the entire actual triple cohort. -/
theorem raw_character_endpoint_upper {X q : ℕ} (v : Window X) (one : Bool)
    (χ : DirichletCharacter ℂ q) (E : ℕ → ℝ)
    (hE : ∀ r t : ℕ, (thirdPrimeRows v 1 0 one r t).Nonempty →
      ‖primePrefix χ ((2*v.hi+1)/(r*t))‖ ≤ E ((2*v.hi+1)/(r*t)) ∧
      ‖primePrefix χ (max t ((2*v.lo+1)/(r*t)))‖ ≤ E (max t ((2*v.lo+1)/(r*t)))) :
    ‖∑ n ∈ raw v (if one then 1 else 0), χ n‖ ≤
      ∑ r ∈ range (cap X+1), ∑ t ∈ range (cap X+1),
        if (thirdPrimeRows v 1 0 one r t).Nonempty then
          E ((2*v.hi+1)/(r*t)) + E (max t ((2*v.lo+1)/(r*t))) else 0 := by
  classical
  rw [raw_character_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => (norm_sum_le _ _).trans ?_)
  apply sum_le_sum
  intro t _
  by_cases h : (thirdPrimeRows v 1 0 one r t).Nonempty
  · rw [if_pos h,norm_mul,fiber_prefix h]
    refine (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans ?_
    exact (norm_sub_le _ _).trans (add_le_add (hE r t h).1 (hE r t h).2)
  · rw [if_neg h,not_nonempty_iff_eq_empty.mp h]
    simp

private theorem sum_inv_range (U : ℕ) : (∑ n ∈ range (U+1), (n:ℝ)⁻¹) = (harmonic U:ℝ) := by
  rw [← Chen.lemma6_sum_Icc_inv_eq_harmonic]
  symm
  apply sum_subset
  · intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  · intro n hn hn'
    have hv := mem_range.mp hn
    have h0 : n=0 := by
      by_contra hh
      exact hn' (mem_Icc.mpr ⟨by omega,by omega⟩)
    simp [h0]

/-- A relative prime-prefix bound throughout the occupied endpoint range
gives a global estimate on the actual triple sum with a harmonic-square loss. -/
theorem raw_character_relative {X q : ℕ} (v : Window X) (one : Bool) (χ : DirichletCharacter ℂ q)
    {δ : ℝ} (hδ : 0≤δ)
    (hp : ∀ Y : ℕ, (cap X)^19 ≤ Y^200 → Y ≤ cap X → ‖∑ n ∈ Nat.primesLE Y, χ n‖ ≤ δ*Y) :
    ‖∑ n ∈ raw v (if one then 1 else 0), χ n‖ ≤
      2*δ*((2*v.hi+1:ℕ):ℝ)*(harmonic (cap X):ℝ)^2 := by
  classical
  have geom (r t : ℕ) (hh : (thirdPrimeRows v 1 0 one r t).Nonempty) :
      max t ((2*v.lo+1)/(r*t)) ≤ (2*v.hi+1)/(r*t) ∧
      (cap X)^19 ≤ (max t ((2*v.lo+1)/(r*t)))^200 ∧ (2*v.hi+1)/(r*t) ≤ cap X ∧ 0<r ∧ 0<t := by
    obtain ⟨u,hu⟩ := hh
    obtain ⟨hi,hr,ht,_,hrt,htu,hreg,_⟩ := mem_filter.mp hu
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
    have hcap : 2*v.hi+1 ≤ cap X := by have hv := v.right; unfold cap; omega
    exact ⟨(max_lt_iff.mpr ⟨htu,hlo⟩).le.trans hhi,
      hreg.1.trans (Nat.pow_le_pow_left (hrt.le.trans (le_max_left _ _)) 200),
      (Nat.div_le_self _ _).trans hcap,hr.pos,ht.pos⟩
  have h := raw_character_endpoint_upper v one χ (fun Y => δ*Y) (by
    intro r t hh
    obtain ⟨hLH,hL,hH,_⟩ := geom r t hh
    simp only [primePrefix_eq_primesLE]
    exact ⟨hp _ (hL.trans (Nat.pow_le_pow_left hLH 200)) hH,hp _ hL (hLH.trans hH)⟩)
  refine h.trans ?_
  let A : ℝ := 2*δ*((2*v.hi+1:ℕ):ℝ)
  calc
    _ ≤ ∑ r ∈ range (cap X+1), ∑ t ∈ range (cap X+1), A*(r:ℝ)⁻¹*(t:ℝ)⁻¹ := by
      apply sum_le_sum
      intro r _
      apply sum_le_sum
      intro t _
      by_cases hh : (thirdPrimeRows v 1 0 one r t).Nonempty
      · rw [if_pos hh]
        obtain ⟨hLH,_,_,hr,ht⟩ := geom r t hh
        have hpos : 0 < (r:ℝ)*t := by exact_mod_cast Nat.mul_pos hr ht
        have hu : (((2*v.hi+1)/(r*t):ℕ):ℝ) ≤ ((2*v.hi+1:ℕ):ℝ)/((r:ℝ)*t) :=
          (le_div_iff₀ hpos).mpr (by exact_mod_cast Nat.div_mul_le_self (2*v.hi+1) (r*t))
        have hl := (show ((max t ((2*v.lo+1)/(r*t)):ℕ):ℝ) ≤ (((2*v.hi+1)/(r*t):ℕ):ℝ) by exact_mod_cast hLH).trans hu
        exact (add_le_add (mul_le_mul_of_nonneg_left hu hδ) (mul_le_mul_of_nonneg_left hl hδ)).trans_eq (by dsimp [A]; ring)
      · rw [if_neg hh]
        dsimp [A]
        positivity
    _ = _ := by
      simp_rw [← mul_sum]
      rw [← sum_mul,← mul_sum,sum_inv_range]
      ring

open Filter Real

/-- A prime-prefix estimate with arbitrary logarithmic saving in polylogarithmic
conductors transfers to arbitrary logarithmic saving on the true triple cohorts. -/
theorem raw_character_of_prime_estimate (K R : ℕ)
    (hprime : ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop,
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 2≤q →
        (q:ℝ) ≤ (log Y)^(R+1) → χ.IsPrimitive →
        ‖∑ p ∈ Nat.primesLE Y, χ p‖ ≤ C*Y/(log Y)^(K+2)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ (v : Window X) (one : Bool)
      (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 2≤q →
      (q:ℝ) ≤ (log (cap X))^R → χ.IsPrimitive →
      ‖∑ n ∈ raw v (if one then 1 else 0), χ n‖ ≤ C*(cap X)/(log (cap X))^K := by
  obtain ⟨C,hC,hp⟩ := hprime
  let A : ℝ := 200/19
  have hA : 0<A := by norm_num [A]
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (max (A^R) 1))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp.and hlog)
  refine ⟨8*C*A^(K+2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max N 2 ^ 200)] with X hX
  intro v one q _ χ hq hqX hχ
  let x : ℝ := cap X
  have hxc : X≤cap X := by unfold cap; omega
  have hn (Y : ℕ) (hy : (cap X)^19 ≤ Y^200) : max N 2 ≤ Y := by
    have hb := (hX.trans hxc).trans ((Nat.le_self_pow (by decide : 19≠0) (cap X)).trans hy)
    by_contra! h
    exact hb.not_gt (Nat.pow_lt_pow_left h (by decide))
  have hxN := hn (cap X) (Nat.pow_le_pow_right (by unfold cap; omega) (by decide))
  have hL : 1 ≤ log x := (le_max_right (A^R) 1).trans (hN _ ((le_max_left _ _).trans hxN)).2
  have hx : 0<x := by dsimp [x]; unfold cap; positivity
  have hLpos : 0<log x := by linarith
  let δ := C*A^(K+2)/(log x)^(K+2)
  have hδ : 0≤δ := by dsimp [δ]; positivity
  have hh := raw_character_relative v one χ hδ (by
    intro Y hy _
    have hyN := hn Y hy
    obtain ⟨hpY,hlogY⟩ := hN Y ((le_max_left _ _).trans hyN)
    have hYL : 0<log (Y:ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_right (A^R) 1).trans hlogY)
    have hcomp : log x ≤ A*log (Y:ℝ) := by
      have h₀ : x^19 ≤ (Y:ℝ)^200 := by
        simpa only [x,Nat.cast_pow] using
          (Nat.cast_le.mpr hy : (((cap X)^19:ℕ):ℝ) ≤ ((Y^200:ℕ):ℝ))
      have h₁ := Real.log_le_log (pow_pos hx 19) h₀
      rw [Real.log_pow,Real.log_pow] at h₁
      dsimp [A]
      norm_num at h₁
      linarith only [h₁]
    have hqY : (q:ℝ) ≤ (log Y)^(R+1) := calc
      _ ≤ (log x)^R := hqX
      _ ≤ (A*log Y)^R := pow_le_pow_left₀ hLpos.le hcomp R
      _ ≤ (log Y)^(R+1) := by
        rw [mul_pow,pow_succ']
        exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hlogY) (pow_nonneg hYL.le _)
    apply (hpY q χ hq hqY hχ).trans
    have hpow := pow_le_pow_left₀ hLpos.le hcomp (K+2)
    rw [mul_pow] at hpow
    dsimp only [δ]
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (pow_pos hYL _) (pow_pos hLpos _)).2
    calc
      _ ≤ (C*Y)*(A^(K+2)*(log Y)^(K+2)) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring)
  have hharm : (harmonic (cap X):ℝ) ≤ 2 * log x := by
    have := harmonic_le_one_add_log (cap X)
    dsimp [x] at hL ⊢
    linarith
  have harm0 : 0 ≤ (harmonic (cap X):ℝ) := by rw [← Chen.lemma6_sum_Icc_inv_eq_harmonic]; positivity
  have hv : ((2*v.hi+1:ℕ):ℝ) ≤ x := by
    dsimp only [x]
    exact_mod_cast (show 2*v.hi+1 ≤ cap X by have := v.right; unfold cap; omega)
  apply hh.trans
  calc
    _ ≤ 2*δ*x*(2*log x)^2 := by gcongr
    _ = _ := by
      change 2*(C*A^(K+2)/(log x)^(K+2))*x*(2*log x)^2 = 8*C*A^(K+2)*x/(log x)^K
      rw [pow_add (log x) K 2]
      field_simp
      ring

/-- Siegel--Walfisz for the original ordered zero-mark and one-mark triple
populations, uniformly in the window and each fixed polylogarithmic conductor range. -/
theorem raw_character_small_conductor (K R : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ (v : Window X) (one : Bool)
      (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 2≤q →
      (q:ℝ) ≤ (log (cap X))^R → χ.IsPrimitive →
      ‖∑ n ∈ raw v (if one then 1 else 0), χ n‖ ≤ C*(cap X)/(log (cap X))^K := by
  apply raw_character_of_prime_estimate
  obtain ⟨C,hC,h⟩ := SGTriplePrimeCharacter.prime_uniform_prefix (K+2) (R+1) (by omega)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with Y hY
  intro q _ χ hq hqY hχ
  exact hY q χ hq hqY hχ Y le_rfl

end SGTripleSmall

#print axioms SGTripleSmall.raw_character_sum
#print axioms SGTripleSmall.raw_character_endpoint_upper
#print axioms SGTripleSmall.raw_character_relative
#print axioms SGTripleSmall.raw_character_of_prime_estimate
#print axioms SGTripleSmall.raw_character_small_conductor

namespace SGTripleDistribution

open Finset SophieGermain SGDirectRosser
open scoped Classical

/-- The grouped factor is a product of two distinct primes above the marking cutoff. -/
def groupedHighPair (X m : ℕ) : Prop :=
  ∃ t u : ℕ, t.Prime ∧ u.Prime ∧ t<u ∧ (cap X)^5≤t^16 ∧ (cap X)^5≤u^16 ∧ t*u=m

/-- Each possible singleton specifies the grouped cofactor uniquely as n/s. -/
noncomputable def groupedSingletons (X n : ℕ) (one : Bool) : Finset ℕ := by
  classical
  exact n.primeFactorsList.toFinset.filter fun s =>
    (if one then (cap X)^19≤s^200 ∧ s^16<(cap X)^5 else (cap X)^5≤s^16) ∧
    groupedHighPair X (n/s)

private theorem two_list {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≤q) :
    (p*q).primeFactorsList = [p,q] := by
  have he := Nat.primeFactorsList_unique (n:=p*q) (l:=[p,q]) (by simp) (by simpa using And.intro hp hq)
  exact he.symm.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise (by simp [hpq])

/-- The pair's product stores its two ordered primes without multiplicity. -/
theorem grouped_pair_unique {t u v w : ℕ} (ht : t.Prime) (hu : u.Prime)
    (hv : v.Prime) (hw : w.Prime) (htu : t<u) (hvw : v<w) (he : t*u=v*w) :
    t=v ∧ u=w := by
  have h := congrArg Nat.primeFactorsList he
  simpa [two_list ht hu htu.le, two_list hv hw hvw.le] using h

private theorem high_pair {X r t : ℕ} (hr : r.Prime) (ht : t.Prime) (hne : r≠t)
    (hR : (cap X)^5≤r^16) (hT : (cap X)^5≤t^16) : groupedHighPair X (r*t) := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨r,t,hr,ht,h,hR,hT,rfl⟩
  · exact ⟨t,r,ht,hr,h,hT,hR,Nat.mul_comm _ _⟩

private theorem not_high_square (X : ℕ) {p : ℕ} (hp : p.Prime) : ¬groupedHighPair X (p*p) := by
  rintro ⟨t,u,ht,hu,hlt,_,_,he⟩
  have h := congrArg Nat.primeFactorsList he
  rw [two_list ht hu hlt.le, two_list hp hp le_rfl] at h
  have h' : t=p ∧ u=p := by simpa using h
  omega

private theorem triple_set {r t u : ℕ} (hr : r.Prime) (ht : t.Prime) (hu : u.Prime) :
    (r*t*u).primeFactorsList.toFinset = {r,t,u} := by
  have h := Nat.primeFactorsList_unique (n:=r*t*u) (l:=[r,t,u])
    (by simp [Nat.mul_assoc]) (by simpa using And.intro hr (And.intro ht hu))
  ext p
  simpa only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false,
    Finset.mem_insert, Finset.mem_singleton] using (h.mem_iff (a:=p)).symm

private theorem quotients {r t u : ℕ} (hr : r.Prime) (ht : t.Prime) (hu : u.Prime) :
    r*t*u/r=t*u ∧ r*t*u/t=r*u ∧ r*t*u/u=r*t := by
  refine ⟨?_,?_,?_⟩
  · rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hr.pos]
  · rw [show r*t*u=t*(r*u) by ring,Nat.mul_div_cancel_left _ ht.pos]
  · exact Nat.mul_div_cancel _ hu.pos

private theorem singletons_one {X r t u : ℕ} (hr : r.Prime) (ht : t.Prime) (hu : u.Prime)
    (htu : t<u) (hrough : (cap X)^19≤r^200) (hmark : r^16<(cap X)^5)
    (hT : (cap X)^5≤t^16) (hU : (cap X)^5≤u^16) :
    groupedSingletons X (r*t*u) true = {r} := by
  classical
  obtain ⟨hqr,_,_⟩ := quotients hr ht hu
  have hpair := high_pair ht hu htu.ne hT hU
  simp [groupedSingletons,triple_set hr ht hu,Finset.filter_insert,Finset.filter_singleton,hqr,
    hrough,hmark,hT.not_gt,hU.not_gt,hpair]

private theorem singletons_zero {X r t u : ℕ} (hr : r.Prime) (ht : t.Prime) (hu : u.Prime)
    (hrt : r<t) (htu : t<u) (hR : (cap X)^5≤r^16)
    (hT : (cap X)^5≤t^16) (hU : (cap X)^5≤u^16) :
    groupedSingletons X (r*t*u) false = {r,t,u} := by
  classical
  obtain ⟨hqr,hqt,hqu⟩ := quotients hr ht hu
  simp [groupedSingletons,triple_set hr ht hu,Finset.filter_insert,Finset.filter_singleton,hqr,hqt,hqu,
    hR,hT,hU,high_pair ht hu htu.ne hT hU,high_pair hr hu (hrt.trans htu).ne hR hU,
    high_pair hr ht hrt.ne hR hT]

/-- An all-high product with one repeated prime has exactly one grouped
representation, with that repeated prime chosen as the singleton. -/
theorem grouped_repeated_singleton {X p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hP : (cap X)^5≤p^16) (hQ : (cap X)^5≤q^16) :
    groupedSingletons X (p*p*q) false = {p} := by
  classical
  obtain ⟨hqp,_,hqq⟩ := quotients hp hp hq
  simp [groupedSingletons,triple_set hp hp hq,Finset.filter_insert,Finset.filter_singleton,hqp,hqq,
    hP,hQ,high_pair hp hq hpq hP hQ,not_high_square X hp]

/-- On each actual raw row the one-mark grouped convolution counts the row once,
and the zero-mark convolution counts it three times. -/
theorem grouped_raw_multiplicity {X n : ℕ} (v : Window X) (one : Bool)
    (hn : n ∈ raw v (if one then 1 else 0)) :
    (groupedSingletons X n one).card = (if one then 1 else 3) := by
  obtain ⟨hi,_,hnd,hrough,hlen,hmarks⟩ := mem_filter.mp hn
  obtain ⟨r,t,u,hf⟩ := List.length_eq_three.mp hlen
  have hs := (Nat.primeFactorsList_sorted n).pairwise
  have hst : (r≤t ∧ r≤u) ∧ t≤u := by simpa [hf] using hs
  have hd : (r≠t ∧ r≠u) ∧ t≠u := by simpa [hf] using hnd
  have hrt := lt_of_le_of_ne hst.1.1 hd.1.1
  have htu := lt_of_le_of_ne hst.2 hd.2
  have hr : r.Prime := Nat.prime_of_mem_primeFactorsList (show r∈n.primeFactorsList by simp [hf])
  have ht : t.Prime := Nat.prime_of_mem_primeFactorsList (show t∈n.primeFactorsList by simp [hf])
  have hu : u.Prime := Nat.prime_of_mem_primeFactorsList (show u∈n.primeFactorsList by simp [hf])
  have hN : n=r*t*u := by
    have hn0 : n≠0 := by have := (mem_Ioc.mp hi).1; omega
    simpa [hf,mul_assoc] using (Nat.prod_primeFactorsList hn0).symm
  have hR := hrough r (by simp [hf])
  have h₁ := Nat.pow_le_pow_left hrt.le 16
  have h₂ := Nat.pow_le_pow_left htu.le 16
  cases one with
  | false =>
    have hR' : (cap X)^5 ≤ r^16 := by
      by_contra! hr'
      simp [hf,hr'] at hmarks
    have hset := singletons_zero hr ht hu hrt htu hR' (hR'.trans h₁) ((hR'.trans h₁).trans h₂)
    rw [hN,hset]
    simp [hd.1.1,hd.1.2,hd.2]
  | true =>
    have hmr : r^16<(cap X)^5 := by
      by_contra! h
      simp [hf,h.not_gt,(h.trans h₁).not_gt,((h.trans h₁).trans h₂).not_gt] at hmarks
    have hT : (cap X)^5≤t^16 := by
      by_contra! h
      simp [hf,hmr,h] at hmarks
    rw [hN,singletons_one hr ht hu htu hR hmr hT (hT.trans h₂)]
    simp

/-- Products on the extra diagonal of the unrestricted all-high convolution. -/
def groupedRepeated (X n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ (cap X)^5≤p^16 ∧ (cap X)^5≤q^16 ∧ p*p*q=n

private theorem rough_of_high {X p : ℕ} (hp : p.Prime) (hh : (cap X)^5≤p^16) :
    (cap X)^19≤p^200 := by
  calc
    _ ≤ (cap X)^20 := Nat.pow_le_pow_right (by unfold cap; omega) (by decide)
    _ = ((cap X)^5)^4 := by ring
    _ ≤ (p^16)^4 := Nat.pow_le_pow_left hh _
    _ = p^64 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hp.pos (by decide)

private theorem repeated_not_raw {X n k : ℕ} (v : Window X) (hn : groupedRepeated X n) :
    n ∉ raw v k := by
  rintro hm
  obtain ⟨p,q,hp,hq,_,_,_,he⟩ := hn
  have hperm := Nat.primeFactorsList_unique (n:=n) (l:=[p,p,q])
    (by simpa [Nat.mul_assoc] using he) (by simp [hp,hq])
  have hnd := hperm.nodup_iff.mpr (mem_filter.mp hm).2.2.1
  simp at hnd

private theorem grouped_support {X n s : ℕ} (v : Window X) (one : Bool)
    (hi : n ∈ Ioc (2*v.lo+1) (2*v.hi+1)) (ho : n%2=1) (hs : s ∈ groupedSingletons X n one) :
    n ∈ raw v (if one then 1 else 0) ∨ (one=false ∧ groupedRepeated X n) := by
  classical
  obtain ⟨hf,hsBand,t,u,ht,hu,htu,hT,hU,he⟩ := mem_filter.mp hs
  have hmem : s∈n.primeFactorsList := List.mem_toFinset.mp hf
  have hsp := Nat.prime_of_mem_primeFactorsList hmem
  have hsd := Nat.dvd_of_mem_primeFactorsList hmem
  have hN : s*t*u=n := by
    rw [Nat.mul_assoc,he,Nat.mul_comm,Nat.div_mul_cancel hsd]
  have hperm := Nat.primeFactorsList_unique (n:=n) (l:=[s,t,u])
    (by simpa [Nat.mul_assoc] using hN) (by simp [hsp,ht,hu])
  have hlen := hperm.length_eq.symm
  let P (p : ℕ) := decide (p^16<(cap X)^5)
  have hmarks := (hperm.filter P).length_eq.symm
  have hh {hS : (cap X)^19≤s^200} : ∀ p ∈ n.primeFactorsList, (cap X)^19≤p^200 := by
    intro p h
    have hm := hperm.mem_iff.mpr h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl
    · exact hS
    · exact rough_of_high ht hT
    · exact rough_of_high hu hU
  have hnod (hst : s≠t) (hsu : s≠u) : n.primeFactorsList.Nodup :=
    hperm.nodup_iff.mp (by simp [hst,hsu,htu.ne])
  cases one with
  | true =>
    change (cap X)^19≤s^200 ∧ s^16<(cap X)^5 at hsBand
    left
    refine mem_filter.mpr ⟨hi,ho,hnod (by rintro rfl; omega) (by rintro rfl; omega),
      hh (hS:=hsBand.1),hlen,?_⟩
    simpa [P,hsBand.2,hT.not_gt,hU.not_gt] using hmarks
  | false =>
    change (cap X)^5≤s^16 at hsBand
    by_cases hst : s=t
    · subst t
      exact Or.inr ⟨rfl,s,u,hsp,hu,htu.ne,hsBand,hU,hN⟩
    by_cases hsu : s=u
    · subst u
      exact Or.inr ⟨rfl,s,t,hsp,ht,hst,hsBand,hT,by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hN⟩
    left
    refine mem_filter.mpr ⟨hi,ho,hnod hst hsu,hh (hS:=rough_of_high hsp hsBand),hlen,?_⟩
    simpa [P,hsBand.not_gt,hT.not_gt,hU.not_gt] using hmarks

/-- Full multiplicity on the odd doubled window, including the repeated-prime
correction. The one-mark identity has no diagonal term. -/
theorem grouped_window_multiplicity {X n : ℕ} (v : Window X) (one : Bool)
    (hi : n ∈ Ioc (2*v.lo+1) (2*v.hi+1)) (ho : n%2=1) :
    (groupedSingletons X n one).card =
      (if n∈raw v (if one then 1 else 0) then (if one then 1 else 3) else 0) +
      (if one=false ∧ groupedRepeated X n then 1 else 0) := by
  classical
  by_cases hraw : n∈raw v (if one then 1 else 0)
  · have hnot : ¬(one=false ∧ groupedRepeated X n) := fun h => repeated_not_raw v h.2 hraw
    simpa only [if_pos hraw,if_neg hnot,add_zero] using grouped_raw_multiplicity v one hraw
  · rw [if_neg hraw,zero_add]
    by_cases hrep : one=false ∧ groupedRepeated X n
    · rw [if_pos hrep,hrep.1]
      obtain ⟨p,q,hp,hq,hpq,hP,hQ,he⟩ := hrep.2
      rw [← he,grouped_repeated_singleton hp hq hpq hP hQ]
      simp
    · rw [if_neg hrep,card_eq_zero]
      exact eq_empty_iff_forall_notMem.mpr fun s hs =>
        (grouped_support v one hi ho hs).elim hraw hrep

/-- Exact grouped count against any complex weight and any subset of the original
odd doubled window, allowing in particular residue classes and characters. -/
theorem grouped_window_sum {X : ℕ} (v : Window X) (one : Bool) (S : Finset ℕ) (f : ℕ → ℂ)
    (hin : ∀ n ∈ S, n ∈ Ioc (2*v.lo+1) (2*v.hi+1) ∧ n%2=1) :
    (∑ n ∈ S, ((groupedSingletons X n one).card:ℂ)*f n) =
      (if one then (1:ℂ) else 3)*(∑ n ∈ S with n∈raw v (if one then 1 else 0), f n) +
      ∑ n ∈ S with one=false ∧ groupedRepeated X n, f n := by
  classical
  rw [sum_filter,sum_filter,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  rw [grouped_window_multiplicity v one (hin n hn).1 (hin n hn).2]
  split_ifs <;> simp_all
  ring

end SGTripleDistribution

#print axioms SGTripleDistribution.grouped_pair_unique
#print axioms SGTripleDistribution.grouped_repeated_singleton
#print axioms SGTripleDistribution.grouped_raw_multiplicity
#print axioms SGTripleDistribution.grouped_window_multiplicity
#print axioms SGTripleDistribution.grouped_window_sum

namespace SGTripleDistribution

open Finset Chen.BombieriVinogradov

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

/-- Every subset of an endpoint interval has a uniform reduced-class error
bound, including subsets defined by restrictions on prime factors. -/
theorem subset_interval_BoundsReduced {A B : ℕ} (hab : A ≤ B) {S : Finset ℕ}
    (hin : S ⊆ Ioc A B) :
    BoundsReduced S (fun m => ((B-A:ℕ):ℝ)/(m.totient:ℝ)+1) := by
  intro m a hm _ _
  let W : ℝ := (B-A:ℕ)
  have hφ : 0<(m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hφm : (m.totient:ℝ)≤m := by exact_mod_cast Nat.totient_le m
  have hw : 0≤W := by dsimp [W]; positivity
  have hup := (abs_le.mp (class_discrepancy A B a m hab hm)).2
  have hcard : (((S.filter fun n => n ≡ a [MOD m]).card):ℝ) ≤
      (((Ioc A B).filter fun n => n ≡ a [MOD m]).card:ℝ) := by
    exact_mod_cast card_le_card (filter_subset_filter _ hin)
  have hsub : (((S.filter fun n => n.Coprime m).card):ℝ) ≤ W := by
    have ht := card_le_card ((filter_subset (fun n => n.Coprime m) S).trans hin)
    simp only [Nat.card_Ioc] at ht
    dsimp [W]
    exact_mod_cast ht
  have hmean := div_le_div_of_nonneg_right hsub hφ.le
  have hlarge := div_le_div_of_nonneg_left hw hφ hφm
  change |_-_| ≤ W/(m.totient:ℝ)+1
  rw [abs_le]
  constructor
  · linarith only [hmean,show 0≤(((S.filter fun n => n ≡ a [MOD m]).card):ℝ) by positivity]
  · change _-W/(m:ℝ)≤1 at hup
    linarith only [hlarge,hup,hcard,show 0≤(((S.filter fun n => n.Coprime m).card):ℝ)/m.totient by positivity]

theorem endpoint_total (A B D : ℕ) :
    (∑ m ∈ Icc 1 D, (((B-A:ℕ):ℝ)/(m.totient:ℝ)+1)) ≤
      ((B-A:ℕ):ℝ)*(harmonic D:ℝ)^2+D := by
  have he : (∑ m ∈ Icc 1 D, (m.totient:ℝ)⁻¹) = primitiveConductorWeight D 1 := by
    unfold primitiveConductorWeight
    apply sum_congr rfl
    intro m hm
    have hm0 : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
    simp [Nat.mem_divisors,hm0]
  have hsum := primitiveConductorWeight_le_invTotient_mul_harmonic_sq D 1 (by decide)
  simp only [Nat.totient_one,Nat.cast_one,inv_one,one_mul] at hsum
  simp only [div_eq_mul_inv, sum_add_distrib, ← mul_sum, he, sum_const, nsmul_eq_mul,
    Nat.card_Icc, Nat.add_sub_cancel, mul_one]
  have hw : 0≤((B-A:ℕ):ℝ) := Nat.cast_nonneg _
  exact add_le_add (mul_le_mul_of_nonneg_left hsum hw) (le_refl _)

end SGTripleDistribution

#print axioms SGTripleDistribution.subset_interval_BoundsReduced
#print axioms SGTripleDistribution.endpoint_total
