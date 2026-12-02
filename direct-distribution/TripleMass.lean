import TripleEstimates

namespace SGDirectRosser

open Real Filter Set Chen Chen.LinearSieve
open scoped Interval Topology

/-- Primes in the left-open, right-closed power interval used by both Abel estimates. -/
noncomputable def triplePrimeBand (x l u : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊x^l⌋₊ ⌊x^u⌋₊).filter Nat.Prime

/-- The ordered second-prime sum at fixed first exponent a and lower second exponent l. -/
noncomputable def tripleSecondPrimeSum (x a l : ℝ) : ℝ :=
  ∑ q ∈ triplePrimeBand x l ((1-a)/2), (1/(1-a-normalizedLog x q))*(q:ℝ)⁻¹

/-- The normalized double prime sum, with second exponent between lower(a) and (1-a)/2. -/
noncomputable def orderedTriplePrimeSum (x l u : ℝ) (lower : ℝ → ℝ) : ℝ :=
  ∑ p ∈ triplePrimeBand x l u, tripleSecondPrimeSum x (normalizedLog x p)
    (lower (normalizedLog x p))*(p:ℝ)⁻¹

/-- Mertens' power-interval limit bounds the mass multiplying the uniform inner error. -/
theorem triple_outer_reciprocal_mass {l u : ℝ} (hl : 0<l) (hlu : l≤u) :
    ∀ᶠ x : ℝ in atTop, (∑ p ∈ triplePrimeBand x l u, (p:ℝ)⁻¹) ≤ log u - log l + 1 := by
  have hlim := primeReciprocal_mertens_power_interval hl (hl.trans_le hlu)
  filter_upwards [hlim.eventually_lt_const (show log u-log l < log u-log l+1 by linarith),
    eventually_gt_atTop (1:ℝ)] with x h hx
  unfold triplePrimeBand
  rw [primeReciprocal_interval_sum_eq (one_lt_rpow hx hl)
    (rpow_le_rpow_of_exponent_le hx.le hlu)]
  exact h.le

private theorem triplePrimeBand_log_mem {x l u : ℝ} (hx : 1<x) {p : ℕ}
    (hp : p ∈ triplePrimeBand x l u) : normalizedLog x p ∈ Icc l u := by
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
  have hx0 := zero_lt_one.trans hx
  have hpl := (Nat.floor_lt (rpow_pos_of_pos hx0 l).le).mp hlo
  have hpu := (Nat.le_floor_iff (rpow_pos_of_pos hx0 u).le).mp hhi
  have h₁ := log_le_log (rpow_pos_of_pos hx0 l) hpl.le
  have h₂ := log_le_log ((rpow_pos_of_pos hx0 l).trans hpl) hpu
  rw [log_rpow hx0] at h₁ h₂
  exact ⟨(le_div_iff₀ (log_pos hx)).mpr h₁, (div_le_iff₀ (log_pos hx)).mpr h₂⟩

private theorem orderedTriplePrimeSum_upper {l u I : ℝ} (hl : 0<l) (hlu : l≤u)
    (hu : u≤1/3) (lower : ℝ → ℝ)
    (horder : ∀ a ∈ Icc l u, 5/16≤lower a ∧ lower a≤(1-a)/2)
    (houter : ∀ δ : ℝ, 0<δ → ∀ᶠ x : ℝ in atTop,
      (∑ p ∈ triplePrimeBand x l u, tripleInnerProfile (normalizedLog x p)
        (lower (normalizedLog x p))*(p:ℝ)⁻¹) ≤ I+δ)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ x : ℝ in atTop, orderedTriplePrimeSum x l u lower ≤ I+ε := by
  let C := log u-log l+1
  have hC : 0<C := by dsimp [C]; linarith [log_le_log hl hlu]
  let δ := (ε/2)/C
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hbudget : δ*C=ε/2 := div_mul_cancel₀ _ hC.ne'
  filter_upwards [uniform_triple_inner_prime_sum (b:=5/16) (by norm_num) δ hδ,
    triple_outer_reciprocal_mass hl hlu, houter (ε/2) (half_pos hε),
    eventually_gt_atTop (1:ℝ)] with x hinner hmass houterx hx
  calc
    orderedTriplePrimeSum x l u lower ≤ ∑ p ∈ triplePrimeBand x l u,
        (tripleInnerProfile (normalizedLog x p) (lower (normalizedLog x p))+δ)*(p:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      have ha := triplePrimeBand_log_mem hx hp
      have hd := hinner (normalizedLog x p) (lower (normalizedLog x p))
        (ha.2.trans hu) (horder _ ha).1 (horder _ ha).2
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (sub_le_iff_le_add'.mp (abs_le.mp hd).2)
    _ = (∑ p ∈ triplePrimeBand x l u, tripleInnerProfile (normalizedLog x p)
        (lower (normalizedLog x p))*(p:ℝ)⁻¹) + δ*(∑ p ∈ triplePrimeBand x l u, (p:ℝ)⁻¹) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (I+ε/2)+δ*C := add_le_add houterx (mul_le_mul_of_nonneg_left hmass hδ.le)
    _ = I+ε := by rw [hbudget]; ring

/-- The one-mark double sum has outer exponents (19/200,5/16] and a fixed
second-factor lower exponent 5/16. -/
theorem one_nested_prime_upper (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ x : ℝ in atTop, orderedTriplePrimeSum x (19/200) (5/16) (fun _ => 5/16) ≤
      (∫ a : ℝ in (19/200)..(5/16), tripleInnerProfile a (5/16)/a) + ε := by
  refine orderedTriplePrimeSum_upper (l:=19/200) (u:=5/16)
    (I:=∫ a : ℝ in (19/200)..(5/16), tripleInnerProfile a (5/16)/a)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => 5/16) ?_ one_outer_prime_upper ε hε
  intro a ha
  exact ⟨le_rfl, by linarith [ha.2]⟩

/-- The zero-mark double sum has outer exponents (5/16,1/3] and an ordered
second-factor lower exponent equal to the first exponent. -/
theorem zero_nested_prime_upper (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ x : ℝ in atTop, orderedTriplePrimeSum x (5/16) (1/3) id ≤
      (∫ a : ℝ in (5/16)..(1/3), tripleInnerProfile a a/a) + ε := by
  refine orderedTriplePrimeSum_upper (l:=5/16) (u:=1/3)
    (I:=∫ a : ℝ in (5/16)..(1/3), tripleInnerProfile a a/a)
    (by norm_num) (by norm_num) (by norm_num) id ?_ zero_outer_prime_upper ε hε
  intro a ha
  exact ⟨ha.1, by change a≤(1-a)/2; linarith [ha.2]⟩

end SGDirectRosser

#print axioms SGDirectRosser.triple_outer_reciprocal_mass
#print axioms SGDirectRosser.one_nested_prime_upper
#print axioms SGDirectRosser.zero_nested_prime_upper

namespace SGTripleDistribution

open Finset Filter Real SophieGermain SGDirectRosser

/-- On the unrestricted input progression, p ↦ 2p+1 bijects all input rows
with the odd products on the original doubled window, for any mark count. -/
theorem raw_card_eq_unrestricted_inputs {X : ℕ} (v : Window X) (k : ℕ) :
    (raw v k).card = (inputs v 1 0 k).card := by
  symm
  refine card_bij' (fun (p : ℕ) _ => 2*p+1) (fun (n : ℕ) _ => (n-1)/2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hi,_,hf⟩ := mem_filter.mp hp
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by omega,hf⟩
  · intro n hn
    obtain ⟨hi,ho,hf⟩ := mem_filter.mp hn
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hi
    have hid : 2*((n-1)/2)+1 = n := by omega
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,Nat.mod_one _,
      by rw [hid]; exact hf⟩
  · intro p _
    omega
  · intro n hn
    have hodd := (mem_filter.mp hn).2.1
    change 2*((n-1)/2)+1 = n
    omega

/-- Exact third-prime decomposition for the unrestricted cardinalities appearing
in the one-mark and zero-mark hypotheses of the weighted lower-bound corollary. -/
theorem raw_card_sum_third {X : ℕ} (v : Window X) (one : Bool) :
    (raw v (if one then 1 else 0)).card =
      ∑ r ∈ range (cap X+1), ∑ t ∈ range (cap X+1), (thirdPrimeRows v 1 0 one r t).card := by
  rw [raw_card_eq_unrestricted_inputs]
  exact rawTriplePool_card_sum_third v 1 0 one (by decide)

/-- Admissible first pairs use just primality of r,t, their order, the fixed mark
conditions, parity and the sorting and window endpoints. -/
def rawThirdPair {X : ℕ} (v : Window X) (one : Bool) (r t : ℕ) : Prop :=
  r.Prime ∧ t.Prime ∧ r<t ∧ tripleFactorRegion X one r t ∧ (r*t).Coprime 2 ∧
    max t ((2*v.lo+1)/(r*t)) ≤ (2*v.hi+1)/(r*t)

private theorem rawThirdPair_of_mem {X : ℕ} {v : Window X} {one : Bool} {r t u : ℕ}
    (hu : u ∈ thirdPrimeRows v 1 0 one r t) : rawThirdPair v one r t := by
  classical
  obtain ⟨hi,hr,ht,_,hrt,htu,hreg,hm⟩ := mem_filter.mp hu
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
  have hprod : (r*t*u).Coprime (2*1) := by
    change Nat.gcd _ _ = 1
    rw [hm.gcd_eq]
    decide
  exact ⟨hr,ht,hrt,hreg,by simpa using (Nat.coprime_mul_iff_left.mp hprod).1,
    (max_lt_iff.mpr ⟨htu,hlo⟩).le.trans hhi⟩

/-- Prime number theorem upper bound for a third factor. Outside the admissible
first pairs the fiber is empty. L and H are the actual integer endpoints. -/
noncomputable def rawThirdPairUpper {X : ℕ} (v : Window X) (one : Bool)
    (A C : ℝ) (r t : ℕ) : ℝ := by
  classical
  let L := max t ((2*v.lo+1)/(r*t))
  let H := (2*v.hi+1)/(r*t)
  exact if rawThirdPair v one r t then
    (((H-L : ℕ):ℝ) + (C*H/(log H)^A + C*L/(log L)^A))/log L else 0

/-- Uniform in the choice of the window, mark class, and contributing prime pair,
the fixed-modulus PNT bounds the unrestricted raw population by an explicit
finite sum with arbitrary logarithmic saving in its endpoint errors. -/
theorem raw_card_pnt_sum_upper (A : ℝ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ (v : Window X) (one : Bool),
      ((raw v (if one then 1 else 0)).card:ℝ) ≤
        ∑ r ∈ range (cap X+1), ∑ t ∈ range (cap X+1), rawThirdPairUpper v one A C r t := by
  classical
  obtain ⟨C,hC,N,hpnt⟩ := thirdPrimeRows_pnt_bounds 1 0 (by decide) (by decide) A hA
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (N^200)] with X hX
  intro v one
  rw [raw_card_sum_third]
  simp only [Nat.cast_sum]
  apply sum_le_sum
  intro r _
  apply sum_le_sum
  intro t _
  by_cases hp : rawThirdPair v one r t
  · obtain ⟨hr,ht,hrt,hreg,hcop,horder⟩ := hp
    let L := max t ((2*v.lo+1)/(r*t))
    let H := (2*v.hi+1)/(r*t)
    have htL : t≤L := le_max_left _ _
    have hNr : N≤r := by
      have hc : X≤cap X := by unfold cap; omega
      have hchain := ((hX.trans hc).trans (Nat.le_self_pow (by decide : 19≠0) (cap X))).trans hreg.1
      by_contra! h
      exact hchain.not_gt (Nat.pow_lt_pow_left h (by decide))
    have hNL : N≤L := (hNr.trans hrt.le).trans htL
    have hLpos : 0<log (L:ℝ) :=
      log_pos (by exact_mod_cast (show 1<L from ht.one_lt.trans_le htL))
    have hbound := (hpnt v one r t hNL horder hr ht hrt hreg
      (by simpa using hcop)).1
    have hp' : rawThirdPair v one r t := ⟨hr,ht,hrt,hreg,hcop,horder⟩
    unfold rawThirdPairUpper
    rw [if_pos hp']
    apply (le_div_iff₀ hLpos).mpr
    simpa only [L, H, Nat.reduceMul, Nat.totient_two, Nat.cast_one, div_one, mul_comm] using hbound
  · have he : thirdPrimeRows v 1 0 one r t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact hp (rawThirdPair_of_mem hu)
    simp [rawThirdPairUpper,hp,he]

end SGTripleDistribution

#print axioms SGTripleDistribution.raw_card_eq_unrestricted_inputs
#print axioms SGTripleDistribution.raw_card_sum_third
#print axioms SGTripleDistribution.raw_card_pnt_sum_upper

namespace SGTripleDistribution

open Finset Real SophieGermain SGDirectRosser Chen

private theorem root_lt_prime_iff (x p m n : ℕ) (hn : 0 < n) :
    (x:ℝ) ^ ((m:ℝ)/n) < p ↔ x^m < p^n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← rpow_lt_rpow_iff (rpow_nonneg (Nat.cast_nonneg x) _) (Nat.cast_nonneg p) hn',
    ← rpow_mul (Nat.cast_nonneg x), div_mul_cancel₀ _ hn'.ne']
  norm_cast

private theorem prime_cutoff_ne {p : ℕ} (hp : p.Prime) (x m n : ℕ) (h : ¬m ∣ n) :
    x^m ≠ p^n := by
  intro he
  have hv := congrArg (fun k : ℕ => k.factorization p) he
  simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul,
    hp.factorization_self, mul_one] at hv
  exact h ⟨_, hv.symm⟩

private theorem mem_band_of_power_bounds {p : ℕ} {x l u : ℝ} (hp : p.Prime)
    (hx : 0 ≤ x) (hl : x^l < p) (hu : (p:ℝ) ≤ x^u) : p ∈ triplePrimeBand x l u :=
  mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (rpow_nonneg hx l)).mpr hl, Nat.le_floor hu⟩, hp⟩

/-- Every eligible ordered raw pair belongs to both finite prime bands in the
corresponding nested Abel sum, including their exact open and closed endpoints. -/
theorem rawThirdPair_mem_bands {X r t : ℕ} {v : Window X} {one : Bool}
    (h : rawThirdPair v one r t) :
    let x : ℝ := cap X
    r ∈ triplePrimeBand x (if one then 19/200 else 5/16) (if one then 5/16 else 1/3) ∧
    t ∈ triplePrimeBand x (if one then 5/16 else normalizedLog x r) ((1-normalizedLog x r)/2) := by
  dsimp only
  obtain ⟨hr,ht,hrt,hregion,_,horder⟩ := h
  have hmul : t*(r*t) ≤ 2*v.hi+1 :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos hr.pos ht.pos)).mp ((le_max_left _ _).trans horder)
  have htcap : t^2*r ≤ cap X := by
    rw [show t^2*r = t*(r*t) by ring]
    exact hmul.trans (by have := v.right; unfold cap; omega)
  have hrcap : r^3 ≤ cap X := by
    rw [show r^3 = r^2*r by ring]
    exact (Nat.mul_le_mul_right r (Nat.pow_le_pow_left hrt.le 2)).trans htcap
  have hx : (1:ℝ) < cap X := by
    exact_mod_cast (show 1 < (2:ℕ)^3 by decide).trans_le ((Nat.pow_le_pow_left hr.two_le 3).trans hrcap)
  have hx0 := zero_lt_one.trans hx
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr.pos
  have hlog : (cap X:ℝ) ^ normalizedLog (cap X) r = r := rpow_logb hx0 hx.ne' hr0
  have hsecond : (t:ℝ) ≤ (cap X:ℝ)^((1-normalizedLog (cap X) r)/2) := by
    rw [show (1-normalizedLog (cap X) r)/2 = (1-normalizedLog (cap X) r)*(1/2) by ring,
      rpow_mul hx0.le, rpow_sub hx0, rpow_one, hlog, ← sqrt_eq_rpow]
    apply le_sqrt_of_sq_le
    apply (le_div_iff₀ hr0).mpr
    exact_mod_cast htcap
  have hb (p : ℕ) (hp : p.Prime) (hb' : (cap X)^5 ≤ p^16) :
      (cap X:ℝ)^(5/16:ℝ) < p := by
    exact (root_lt_prime_iff (cap X) p 5 16 (by decide)).mpr
      (lt_of_le_of_ne hb' (prime_cutoff_ne hp (cap X) 5 16 (by decide)))
  obtain ⟨hrough, hmark⟩ := hregion
  cases one
  · have hb' : (cap X)^5 ≤ r^16 := hmark
    have hfirst : (r:ℝ) ≤ (cap X:ℝ)^(1/3:ℝ) := by
      apply le_of_not_gt
      intro hlt
      have hlt' := (root_lt_prime_iff (cap X) r 1 3 (by decide)).mp (by simpa using hlt)
      exact (not_lt_of_ge hrcap) (by simpa using hlt')
    refine ⟨mem_band_of_power_bounds hr hx0.le (hb r hr hb') hfirst,
      mem_band_of_power_bounds ht hx0.le ?_ hsecond⟩
    change (cap X:ℝ)^normalizedLog (cap X) r < t
    rw [hlog]
    exact_mod_cast hrt
  · have hmarks : r^16 < (cap X)^5 ∧ (cap X)^5 ≤ t^16 := hmark
    have hl := (root_lt_prime_iff (cap X) r 19 200 (by decide)).mpr
      (lt_of_le_of_ne hrough (prime_cutoff_ne hr (cap X) 19 200 (by decide)))
    have hu : (r:ℝ) ≤ (cap X:ℝ)^(5/16:ℝ) :=
      le_of_not_gt (fun he => hmarks.1.not_gt ((root_lt_prime_iff (cap X) r 5 16 (by decide)).mp he))
    exact ⟨mem_band_of_power_bounds hr hx0.le hl hu,
      mem_band_of_power_bounds ht hx0.le (hb t ht hmarks.2) hsecond⟩

end SGTripleDistribution

#print axioms SGTripleDistribution.rawThirdPair_mem_bands

namespace SGTripleDistribution

open Filter Real SophieGermain SGDirectRosser
open scoped Topology

private theorem pair_geometry {X r t : ℕ} {v : Window X} {one : Bool}
    (hp : rawThirdPair v one r t) :
    let K := (r:ℝ)*t
    let Y := (cap X:ℝ)/K
    let L : ℝ := (max t ((2*v.lo+1)/(r*t)) : ℕ)
    let H : ℝ := ((2*v.hi+1)/(r*t) : ℕ)
    1<L ∧ L≤H ∧ H≤Y ∧ Y≤3*L ∧
      H-L≤2*((v.hi-v.lo:ℕ):ℝ)/K+1 ∧ (cap X:ℝ)^(19/200:ℝ)≤L ∧
      log (cap X)≤16*log L := by
  intro K Y L H
  obtain ⟨hr,ht,hrt,hreg,_,hLH⟩ := hp
  have hK : 0<K := by dsimp [K]; exact_mod_cast Nat.mul_pos hr.pos ht.pos
  have hn : 0<r*t := Nat.mul_pos hr.pos ht.pos
  have htL : (t:ℝ)≤L := by dsimp only [L]; exact_mod_cast (le_max_left t ((2*v.lo+1)/(r*t)))
  have hL : 1<L := (by exact_mod_cast ht.one_lt : (1:ℝ)<t).trans_le htL
  have hLH' : L≤H := by dsimp only [L,H]; exact_mod_cast hLH
  have hfloor : (2*v.lo+1) < (max t ((2*v.lo+1)/(r*t))+1)*(r*t) := by
    exact (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_of_le (le_max_right _ _))
  have hf : 2*(v.lo:ℝ)+1 < (L+1)*K := by dsimp only [L,K]; exact_mod_cast hfloor
  have he : H*K ≤ 2*(v.hi:ℝ)+1 := by dsimp only [H,K]; exact_mod_cast Nat.div_mul_le_self (2*v.hi+1) (r*t)
  have hhi : 2*(v.hi:ℝ)+1 ≤ (cap X:ℝ) := by
    exact_mod_cast (show 2*v.hi+1≤cap X by unfold cap; have := v.right; omega)
  have hlo : (cap X:ℝ) ≤ 2*(2*(v.lo:ℝ)+1) := by
    exact_mod_cast (show cap X ≤ 2*(2*v.lo+1) by unfold cap; have := v.left; omega)
  have hH : H≤Y := (le_div_iff₀ hK).mpr (he.trans hhi)
  have htwoL : 2≤L := (by exact_mod_cast ht.two_le : (2:ℝ)≤t).trans htL
  have hY : Y≤3*L := (div_le_iff₀ hK).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr htwoL) hK.le])
  have hwidth : H-L≤2*((v.hi-v.lo:ℕ):ℝ)/K+1 := by
    rw [Nat.cast_sub v.ordered]
    have hs : H-L-1≤2*((v.hi:ℝ)-v.lo)/K := (le_div_iff₀ hK).mpr (by nlinarith only [he,hf])
    linarith
  have hrpow : (cap X:ℝ)^(19/200:ℝ) ≤ r := by
    apply (rpow_le_rpow_iff (rpow_nonneg (by positivity) _) (by positivity) (by norm_num : (0:ℝ)<200)).mp
    rw [←rpow_mul (by positivity), show (19/200:ℝ)*200=19 by norm_num]
    exact_mod_cast hreg.1
  have hpow := (hrpow.trans (by exact_mod_cast hrt.le : (r:ℝ)≤t)).trans htL
  have hx : (0:ℝ)<cap X := by unfold cap; positivity
  have hlog := log_le_log (rpow_pos_of_pos hx _) hpow
  rw [log_rpow hx] at hlog
  exact ⟨hL,hLH',hH,hY,hwidth,hpow,by linarith [log_pos hL]⟩

private theorem relative_comparison {Y L H W C δ ε ℓ : ℝ} (n : ℕ)
    (hW : 0≤W) (hC : 0≤C) (hδ : 0<δ) (hε : (1+δ)^2≤1+ε)
    (hL : 1<L) (hLH : L≤H) (hHY : H≤Y) (hYL : Y≤3*L)
    (hwidth : H-L≤W+1) (hℓ : 0<ℓ) (hlog : ℓ≤16*log L)
    (hfloor : ℓ^n≤Y) (hlog3 : 16*log 3≤δ*ℓ)
    (hbudget : (1+2*C*16^n)*Y/ℓ^n ≤ δ*W) :
    ((H-L)+(C*H/(log H)^n + C*L/(log L)^n))/log L ≤ (1+ε)*W/log Y := by
  have hl := log_pos hL
  have hH := hL.trans_le hLH
  have hy := hH.trans_le hHY
  have hYlog := log_pos hy
  have hlogH := log_le_log (zero_lt_one.trans hL) hLH
  have he (a : ℝ) (ha : L≤a) (ha' : a≤Y) : C*a/(log a)^n ≤ C*16^n*Y/ℓ^n := by
    have hla := hl.trans_le (log_le_log (zero_lt_one.trans hL) ha)
    have hcomp : ℓ^n ≤ 16^n*(log a)^n := by
      rw [←mul_pow]
      exact pow_le_pow_left₀ hℓ.le (hlog.trans (by gcongr)) _
    rw [div_le_div_iff₀ (pow_pos hla n) (pow_pos hℓ n)]
    calc
      C*a*ℓ^n ≤ C*Y*(16^n*(log a)^n) := by gcongr
      _ = _ := by ring
  have heH := he H hLH hHY
  have heL := he L le_rfl (hLH.trans hHY)
  have h1 : 1 ≤ Y/ℓ^n := (one_le_div (pow_pos hℓ n)).mpr hfloor
  have hnum : H-L+(C*H/(log H)^n+C*L/(log L)^n) ≤ (1+δ)*W := by
    rw [show (1+2*C*16^n)*Y/ℓ^n = Y/ℓ^n+2*(C*16^n*Y/ℓ^n) by ring] at hbudget
    linarith
  have hy3 := log_le_log (zero_lt_one.trans hy) hYL
  rw [log_mul (by norm_num) (zero_lt_one.trans hL).ne'] at hy3
  have hYrel : log Y≤(1+δ)*log L := by
    nlinarith only [hy3,hlog3,mul_le_mul_of_nonneg_left hlog hδ.le]
  rw [div_le_div_iff₀ hl hYlog]
  calc
    _ ≤ ((1+δ)*W)*((1+δ)*log L) :=
      (mul_le_mul_of_nonneg_right hnum hYlog.le).trans
        (mul_le_mul_of_nonneg_left hYrel (mul_nonneg (by linarith) hW))
    _ = (1+δ)^2*(W*log L) := by ring
    _ ≤ (1+ε)*(W*log L) := mul_le_mul_of_nonneg_right hε (mul_nonneg hW hl.le)
    _ = _ := by ring

private theorem capRealTendsto : Tendsto (fun X : ℕ => (cap X:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun X => by exact_mod_cast (show X≤cap X by unfold cap; omega))
    tendsto_natCast_atTop_atTop

/-- The rounded endpoint and fixed-modulus prime-number-theorem errors can be
absorbed into arbitrarily small relative slack, uniformly over all eligible
ordered pairs on inverse-logarithmic windows. -/
theorem rawThirdPairUpper_relative (v : (X : ℕ) → Window X) (j : ℕ) (hv : InverseLogWindows v j)
    (C : ℝ) (hC : 0≤C) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (one : Bool) (r t : ℕ), rawThirdPair (v X) one r t →
      rawThirdPairUpper (v X) one ((j+2:ℕ):ℝ) C r t ≤
        (1+ε)*(2*(((v X).hi-(v X).lo:ℕ):ℝ)/((r:ℝ)*t))/log ((cap X:ℝ)/((r:ℝ)*t)) := by
  obtain ⟨d,_,hd,_,hwin⟩ := hv
  let δ := min (ε/3) 1
  have hδ : 0<δ := lt_min (by positivity) zero_lt_one
  have hδ1 : δ≤1 := min_le_right _ _
  have hδε : (1+δ)^2≤1+ε := by nlinarith [min_le_left (ε/3) 1, mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
  let B : ℝ := 1+2*C*16^(j+2)
  have hB : 0≤B := by dsimp [B]; positivity
  have hlogTop := tendsto_log_atTop.comp capRealTendsto
  have hlogSq := (tendsto_pow_atTop (α:=ℝ) (by decide : 2≠0)).comp hlogTop
  have hlittle := ((isLittleO_log_rpow_rpow_atTop ((j+2:ℕ):ℝ) (by norm_num : (0:ℝ)<19/200)).comp_tendsto
    capRealTendsto).tendsto_div_nhds_zero
  filter_upwards [hwin, eventually_ge_atTop (2:ℕ),
    hlogTop.eventually (eventually_ge_atTop (16*log 3/δ)),
    hlogSq.eventually (eventually_ge_atTop (5*B/(2*δ*d))),
    hlittle.eventually_lt_const (by norm_num : (0:ℝ)<1)] with X hw hX h3 hs hf
  intro one r t hp
  let x := (cap X:ℝ)
  let ℓ := log x
  let K := (r:ℝ)*t
  let W := (((v X).hi-(v X).lo:ℕ):ℝ)
  let L := max t ((2*(v X).lo+1)/(r*t))
  let H := (2*(v X).hi+1)/(r*t)
  have hx : 1<x := by dsimp [x,cap]; push_cast; linarith [show (2:ℝ)≤X by exact_mod_cast hX]
  have hℓ : 0<ℓ := log_pos hx
  have hXlog : 0<log (X:ℝ) := log_pos (by exact_mod_cast (show 1<X by omega))
  have hK : 0<K := by dsimp [K]; exact_mod_cast Nat.mul_pos hp.1.pos hp.2.1.pos
  have hW : 0≤W := Nat.cast_nonneg _
  obtain ⟨hl,hLH,hHY,hYL,hwidth,hrough,hlog⟩ := pair_geometry hp
  change ℓ^((j+2:ℕ):ℝ) / x^(19/200:ℝ) < 1 at hf
  rw [rpow_natCast] at hf
  have hF : ℓ^(j+2)≤x/K := ((div_lt_one (rpow_pos_of_pos (zero_lt_one.trans hx) _)).mp hf).le.trans
    ((hrough.trans hLH).trans hHY)
  change 16*log 3/δ≤ℓ at h3
  change 5*B/(2*δ*d)≤ℓ^2 at hs
  have hden : 0<2*δ*d := by positivity
  have hbs := (div_le_iff₀ hden).mp hs
  have hx5 : x≤5*X := by dsimp [x,cap]; push_cast; linarith [show (2:ℝ)≤X by exact_mod_cast hX]
  have hXcap : (X:ℝ)≤x := by dsimp only [x]; exact_mod_cast (show X≤cap X by unfold cap; omega)
  have hWlo : d*X/ℓ^j ≤ W := (div_le_div_of_nonneg_left (by positivity) (pow_pos hXlog j)
    (pow_le_pow_left₀ hXlog.le (log_le_log (by positivity) hXcap) j)).trans hw.1
  have hmass : B*x/ℓ^(j+2) ≤ 2*δ*W := by
    calc
      _ ≤ 2*δ*(d*X/ℓ^j) := by
        rw [div_le_iff₀ (pow_pos hℓ _),pow_add]
        calc
          B*x ≤ (5*B)*(X:ℝ) := by nlinarith only [mul_le_mul_of_nonneg_left hx5 hB]
          _ ≤ (ℓ^2*(2*δ*d))*(X:ℝ) := mul_le_mul_of_nonneg_right hbs (Nat.cast_nonneg X)
          _ = _ := by field_simp [hℓ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hWlo (by positivity)
  have hb : B*(x/K)/ℓ^(j+2) ≤ δ*(2*W/K) := by
    calc
      _ = (B*x/ℓ^(j+2))/K := by ring
      _ ≤ (2*δ*W)/K := div_le_div_of_nonneg_right hmass hK.le
      _ = _ := by ring
  have h := relative_comparison (j+2) (Y:=x/K) (L:=(L:ℝ)) (H:=(H:ℝ)) (W:=2*W/K)
    (by positivity) hC hδ hδε hl hLH hHY hYL hwidth hℓ hlog hF
    (by simpa only [mul_comm] using (div_le_iff₀ hδ).mp h3) hb
  unfold rawThirdPairUpper
  rw [if_pos hp,Nat.cast_sub hp.2.2.2.2.2]
  simpa only [rpow_natCast] using h

end SGTripleDistribution

#print axioms SGTripleDistribution.rawThirdPairUpper_relative

namespace SGTripleDistribution

open Real Finset Filter SophieGermain SGDirectRosser Chen Chen.LinearSieve

private theorem sum_on_support {α : Type*} [DecidableEq α] (D S : Finset α)
    (f g : α → ℝ) (hpos : ∀ i ∈ S, 0 ≤ g i)
    (h : ∀ i ∈ D, f i ≤ if i ∈ S then g i else 0) :
    ∑ i ∈ D, f i ≤ ∑ i ∈ S, g i := by
  calc
    _ ≤ ∑ i ∈ D, if i ∈ S then g i else 0 := sum_le_sum h
    _ = ∑ i ∈ D.filter (· ∈ S), g i := (sum_filter ..).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun _ hi => (mem_filter.mp hi).2) (fun i hi _ => hpos i hi)

private theorem band_log_upper {x l u : ℝ} (hx : 1<x) {p : ℕ}
    (hp : p ∈ triplePrimeBand x l u) : normalizedLog x p ≤ u := by
  have hpr := (mem_filter.mp hp).2
  have hu := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hx0 := zero_lt_one.trans hx
  have hb := (Nat.le_floor_iff (rpow_pos_of_pos hx0 u).le).mp hu
  have hl := log_le_log (show 0<(p:ℝ) by exact_mod_cast hpr.pos) hb
  rw [log_rpow hx0] at hl
  exact (div_le_iff₀ (log_pos hx)).mpr hl

/-- Change from the logarithm of the third-factor scale to the prime-sum
kernel, before any error terms or inequalities are introduced. -/
theorem third_scale_identity {x r t : ℝ} (hx : 1<x) (hr : 0<r) (ht : 0<t)
    (h δ : ℝ) :
    (1+δ)*(2*h/(r*t))/log (x/(r*t)) =
      ((1+δ)*(2*h/log x))*((1/(1-normalizedLog x r-normalizedLog x t))*t⁻¹*r⁻¹) := by
  have hl : log (x/(r*t)) = (1-normalizedLog x r-normalizedLog x t)*log x := by
    rw [log_div (zero_lt_one.trans hx).ne' (mul_pos hr ht).ne', log_mul hr.ne' ht.ne']
    unfold normalizedLog
    field_simp [(log_pos hx).ne']
    ring
  rw [hl]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- An upper estimate for each eligible pair sums directly into the ordered
double sum. The two factor bands may depend on the mark class and on the
first prime. Both the counting window and its scale are unchanged. -/
theorem raw_sum_to_nested {X : ℕ} (v : Window X) (one : Bool) (A C δ l u : ℝ)
    (lower : ℝ → ℝ) (hx : 1<(cap X:ℝ)) (hu : u≤1/3) (hδ : 0≤δ)
    (hband : ∀ r t, rawThirdPair v one r t →
      r ∈ triplePrimeBand (cap X) l u ∧
      t ∈ triplePrimeBand (cap X) (lower (normalizedLog (cap X) r))
        ((1-normalizedLog (cap X) r)/2))
    (hloc : ∀ r t, rawThirdPair v one r t →
      rawThirdPairUpper v one A C r t ≤
        (1+δ)*(2*((v.hi-v.lo:ℕ):ℝ)/((r:ℝ)*t))/log ((cap X:ℝ)/((r:ℝ)*t))) :
    (∑ r ∈ range (cap X+1), ∑ t ∈ range (cap X+1), rawThirdPairUpper v one A C r t) ≤
      ((1+δ)*rawScale v)*orderedTriplePrimeSum (cap X) l u lower := by
  classical
  let x : ℝ := cap X
  let R := triplePrimeBand x l u
  let T (r : ℕ) := triplePrimeBand x (lower (normalizedLog x r)) ((1-normalizedLog x r)/2)
  let B := (1+δ)*rawScale v
  let w (r t : ℕ) : ℝ := (1/(1-normalizedLog x r-normalizedLog x t))*(t:ℝ)⁻¹*(r:ℝ)⁻¹
  have hB : 0≤B := by
    dsimp [B, rawScale]
    positivity [log_pos hx]
  have hw (r : ℕ) (hr : r ∈ R) (t : ℕ) (ht : t ∈ T r) : 0≤B*w r t := by
    have ha := (band_log_upper hx hr).trans hu
    have hb := band_log_upper hx ht
    change normalizedLog x t ≤ (1-normalizedLog x r)/2 at hb
    have hd : 0 ≤ 1-normalizedLog x r-normalizedLog x t := by linarith
    dsimp [w]
    positivity
  have hm : (∑ r ∈ range (cap X+1), ∑ t ∈ range (cap X+1), rawThirdPairUpper v one A C r t) ≤
      ∑ r ∈ R, ∑ t ∈ T r, B*w r t := by
    apply sum_on_support _ _ _ _ (fun r hr => sum_nonneg (hw r hr))
    intro r _
    by_cases hr : r ∈ R
    · rw [if_pos hr]
      apply sum_on_support _ _ _ _ (hw r hr)
      intro t _
      by_cases he : rawThirdPair v one r t
      · rw [if_pos (hband r t he).2]
        have h := hloc r t he
        rw [third_scale_identity hx (by exact_mod_cast he.1.pos)
          (by exact_mod_cast he.2.1.pos)] at h
        exact h
      · simp only [rawThirdPairUpper, if_neg he]
        split_ifs with ht
        · exact hw r hr t ht
        · rfl
    · rw [if_neg hr]
      apply le_of_eq
      exact sum_eq_zero fun t _ => by
        have hn : ¬rawThirdPair v one r t := fun he => hr (hband r t he).1
        simp [rawThirdPairUpper,hn]
  refine hm.trans_eq ?_
  unfold orderedTriplePrimeSum tripleSecondPrimeSum
  simp only [B, R, T, w, mul_sum, sum_mul, x]

end SGTripleDistribution

#print axioms SGTripleDistribution.third_scale_identity
#print axioms SGTripleDistribution.raw_sum_to_nested

namespace SGTripleDistribution

open Real Filter Set SophieGermain SGDirectRosser Chen Chen.LinearSieve
open scoped Interval Topology

private theorem nested_rounded (one : Bool) (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ x : ℝ in atTop, orderedTriplePrimeSum x (if one then 19/200 else 5/16)
      (if one then 5/16 else 1/3) (fun a => if one then 5/16 else a) ≤
      (if one then oneLoss/2 else zeroLoss/4)+δ := by
  cases one
  · have he : (∫ t : ℝ in (5/16)..(1/3), tripleInnerProfile t t/t) =
        ∫ t : ℝ in (5/16)..(1/3), log ((1-t-t)/t)/(t*(1-t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [tripleInnerProfile, div_eq_mul_inv, mul_inv_rev]
      ring
    filter_upwards [zero_nested_prime_upper δ hδ] with x hx
    rw [he] at hx
    change orderedTriplePrimeSum x (5/16) (1/3) id ≤ zeroLoss/4+δ
    unfold zeroLoss
    linarith only [hx, original_zeroMarkTripleUpper]
  · have he : (∫ t : ℝ in (19/200)..(5/16), tripleInnerProfile t (5/16)/t) =
        ∫ t : ℝ in (19/200)..(5/16), log ((1-t-5/16)/(5/16))/(t*(1-t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [tripleInnerProfile, div_eq_mul_inv, mul_inv_rev]
      ring
    filter_upwards [one_nested_prime_upper δ hδ] with x hx
    rw [he] at hx
    change orderedTriplePrimeSum x (19/200) (5/16) (fun _ => 5/16) ≤ oneLoss/2+δ
    unfold oneLoss
    linarith only [hx, original_oneMarkTripleUpper]

/-- The unrestricted raw triple masses on the actual moving windows have
the two numerical upper coefficients required by the switched sieve. -/
theorem raw_window_mass_upper (v : (X : ℕ) → Window X) (j : ℕ) (hv : InverseLogWindows v j)
    (one : Bool) : Upper (fun X => rawScale (v X))
      (fun X => ((raw (v X) (if one then 1 else 0)).card:ℝ))
      (if one then oneLoss/2 else zeroLoss/4) := by
  intro ε hε
  let M : ℝ := if one then oneLoss/2 else zeroLoss/4
  let δ := min (ε/4) 1
  have hδ : 0<δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ≤1 := min_le_right _ _
  have hδε : δ≤ε/4 := min_le_left _ _
  have hM : M≤2 := by cases one <;> norm_num [M,oneLoss,zeroLoss]
  have hclose : (1+δ)*(M+δ)≤M+ε := by
    nlinarith only [hδε, mul_nonneg hδ.le (sub_nonneg.mpr hM),
      mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
  have hcap : Tendsto (fun X : ℕ => (cap X:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun X => by exact_mod_cast (show X≤cap X by unfold cap; omega))
      tendsto_natCast_atTop_atTop
  obtain ⟨C,hC,hraw⟩ := raw_card_pnt_sum_upper ((j+2:ℕ):ℝ) (by positivity)
  filter_upwards [hraw, rawThirdPairUpper_relative v j hv C hC.le δ hδ,
    hcap.eventually (nested_rounded one δ hδ),hcap.eventually_gt_atTop 1] with X hP hloc hsum hx
  have hu : (if one then (5/16:ℝ) else 1/3) ≤ 1/3 := by cases one <;> norm_num
  have hb := raw_sum_to_nested (v X) one ((j+2:ℕ):ℝ) C δ
    (if one then 19/200 else 5/16) (if one then 5/16 else 1/3)
    (fun a => if one then 5/16 else a) hx hu hδ.le
    (fun _ _ hp => rawThirdPair_mem_bands hp) (hloc one)
  have hscale : 0≤rawScale (v X) := by unfold rawScale; positivity [log_pos hx]
  calc
    _ ≤ _ := (hP (v X) one).trans hb
    _ ≤ ((1+δ)*rawScale (v X))*(M+δ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((1+δ)*(M+δ))*rawScale (v X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hclose hscale

/-- For W the only additional inputs are now reduced progression estimates
for the unrestricted one-mark and zero-mark triple-product populations. -/
theorem original_W_lower_of_triple_distribution (v : (X : ℕ) → Window X) (j : ℕ)
    (hv : InverseLogWindows v j) {Q c : ℕ} (hQ : 0<Q) (he : 2∣Q)
    (hc : c.Coprime Q) (hcl : c<Q) (had : (2*c+1).Coprime Q)
    (bvOne : ∀ a : ℝ, 0<a → a<1/4 → ReducedBV v Q 1 a)
    (bvZero : ∀ a : ℝ, 0<a → a<1/4 → ReducedBV v Q 0 a) :
    Lower (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).W) lowerCoeff :=
  original_window_W_lower_of_reduced_triples v j hv hQ he hc hcl had
    (raw_window_mass_upper v j hv true) (raw_window_mass_upper v j hv false) bvOne bvZero

end SGTripleDistribution

#print axioms SGTripleDistribution.raw_window_mass_upper
#print axioms SGTripleDistribution.original_W_lower_of_triple_distribution
