import DirectDistribution
import ChenTheorem.Lemma9.LinearSieve.PrimeAbelAbsolute
import ChenTheorem.Lemma9.LinearSieve.LogPowerSubstitution
import Mathlib.Tactic

namespace SGDirectRosser

open SophieGermain Finset Filter

/-- The raw triple cohort prior to testing whether the input itself is prime.
The Boolean selects exactly one marked factor or exactly zero. -/
def rawTriplePool {X : ℕ} (v : Window X) (Q c : ℕ) (one : Bool) : Finset ℕ :=
  (Ioc v.lo v.hi).filter fun n => n % Q = c ∧ (factors n).Nodup ∧
    (∀ r ∈ factors n, (cap X)^19 ≤ r^200) ∧ (factors n).length = 3 ∧
    marks X n = (if one then 1 else 0)

/-- Testing primality in the raw pool recovers the project's exact triple count. -/
theorem rawTriplePool_prime_mass {X : ℕ} (v : Window X) (Q c : ℕ) (one : Bool) :
    ((if one then (counts v Q c).tripleOne else (counts v Q c).tripleZero : ℕ) : ℝ) =
      ∑ n ∈ rawTriplePool v Q c one, if n.Prime then (1:ℝ) else 0 := by
  cases one <;> change ((∑ n ∈ rows v Q c, if (factors n).length = 3 ∧ marks X n = _ then 1 else 0 : ℕ) : ℝ) = _
  all_goals
    simp only [rows,rawTriplePool,Finset.sum_filter,Nat.cast_sum,Bool.false_eq_true,if_false,if_true]
    apply sum_congr rfl
    intro n _
    split_ifs <;> simp_all

/-- A finite Selberg upper bound for each triple count, with a freely chosen
model mass and its explicit discrepancy over divisor progressions. -/
theorem rawTriplePool_upper_explicit {X : ℕ} (v : Window X) (Q c R : ℕ) (one : Bool)
    (M : ℝ) (hR : 1 ≤ R) (hX : R ≤ X) :
    ((if one then (counts v Q c).tripleOne else (counts v Q c).tripleZero : ℕ) : ℝ) ≤
      M / switchDenominator Q R + switchRemainder (rawTriplePool v Q c one) Q R M := by
  rw [rawTriplePool_prime_mass]
  have hodd : ¬2 ∣ SophieGermain.sieveProduct Q R := by
    intro h
    exact (mem_filter.mp ((prime_dvd_sieveProduct Q R Nat.prime_two).mp h)).2.2.1 rfl
  apply SGOptimized.row_prime_upper_explicit _ _ R (sieveProduct_squarefree Q R) hodd M hR
  intro n hn hp hd
  have hmem := (prime_dvd_sieveProduct Q R hp).mp hd
  have hin := (mem_Ioc.mp (mem_filter.mp hn).1).1
  have hr := mem_range.mp (mem_filter.mp hmem).1
  have hl := v.left
  omega

/-- Raw mass divided by the Selberg denominator and a negligible weighted
discrepancy suffice for either required triple upper estimate. -/
theorem triple_upper_from_raw (v : (X : ℕ) → Window X) (Q c : ℕ) (one : Bool)
    (R : ℕ → ℕ) (M : ℕ → ℝ) (K : ℝ)
    (hR : ∀ᶠ X in atTop, 1 ≤ R X ∧ R X ≤ X)
    (mass : Upper (fun X => scale (v X) Q) (fun X => M X / switchDenominator Q (R X)) K)
    (dist : Upper (fun X => scale (v X) Q)
      (fun X => switchRemainder (rawTriplePool (v X) Q c one) Q (R X) (M X)) 0) :
    Upper (fun X => scale (v X) Q)
      (fun X => ((if one then (counts (v X) Q c).tripleOne else (counts (v X) Q c).tripleZero : ℕ) : ℝ)) K := by
  intro ε hε
  filter_upwards [mass (ε/2) (half_pos hε),dist (ε/2) (half_pos hε),hR] with X hm hd hr
  apply (rawTriplePool_upper_explicit (v X) Q c (R X) one (M X) hr.1 hr.2).trans
  linarith only [hm,hd]

/-- With the actual raw cohort cardinalities as masses, the remaining inputs
to the original W lower bound are two raw counts and their divisor discrepancies. -/
theorem original_window_W_lower_of_raw_triples (v : (X : ℕ) → Window X) (j : ℕ)
    (hv : InverseLogWindows v j) {Q c : ℕ} (hQ : 0<Q) (he : 2 ∣ Q)
    (hc : c.Coprime Q) (hcl : c<Q) (hadm : (2*c+1).Coprime Q)
    (R : Bool → ℕ → ℕ) (hR : ∀ one, ∀ᶠ X in atTop, 1 ≤ R one X ∧ R one X ≤ X)
    (mass : ∀ one, Upper (fun X => scale (v X) Q)
      (fun X => ((rawTriplePool (v X) Q c one).card : ℝ) / switchDenominator Q (R one X))
      (if one then 2*oneLoss else zeroLoss))
    (dist : ∀ one, Upper (fun X => scale (v X) Q)
      (fun X => switchRemainder (rawTriplePool (v X) Q c one) Q (R one X)
        (rawTriplePool (v X) Q c one).card) 0) :
    Lower (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).W) lowerCoeff := by
  have hh (one : Bool) := triple_upper_from_raw v Q c one (R one)
    (fun X => ((rawTriplePool (v X) Q c one).card : ℝ)) _ (hR one) (mass one) (dist one)
  apply original_window_W_lower_of_two_uppers v j hv hQ he hc hcl hadm _ (hh false)
  intro ε hε
  filter_upwards [hh true (2*ε) (by positivity)] with X hX
  change ((counts (v X) Q c).tripleOne : ℝ) ≤ (2*oneLoss+2*ε)*scale (v X) Q at hX
  linarith only [hX]

end SGDirectRosser

#print axioms SGDirectRosser.rawTriplePool_prime_mass
#print axioms SGDirectRosser.rawTriplePool_upper_explicit
#print axioms SGDirectRosser.triple_upper_from_raw
#print axioms SGDirectRosser.original_window_W_lower_of_raw_triples

namespace SGDirectRosser

open SophieGermain Finset

/-- Powers encode the two possible regions for the least and second least factors. -/
def tripleFactorRegion (X : ℕ) (one : Bool) (r t : ℕ) : Prop :=
  (cap X)^19 ≤ r^200 ∧ if one then r^16 < (cap X)^5 ∧ (cap X)^5 ≤ t^16 else (cap X)^5 ≤ r^16

private theorem triple_sorted {n r t u : ℕ} (hr : r.Prime) (ht : t.Prime) (hu : u.Prime)
    (hrt : r<t) (htu : t<u) (hn : r*t*u = companion n) : factors n = [r,t,u] := by
  have hperm := Nat.primeFactorsList_unique (n:=companion n) (l:=[r,t,u])
    (by simpa [Nat.mul_assoc] using hn) (by simpa using And.intro hr (And.intro ht hu))
  apply hperm.symm.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise
  simp [hrt.le,htu.le,(hrt.trans htu).le]

private theorem triple_region_iff {X n r t u : ℕ} (one : Bool) (hf : factors n = [r,t,u])
    (hrt : r<t) (htu : t<u) :
    ((∀ p ∈ factors n, (cap X)^19 ≤ p^200) ∧ marks X n = (if one then 1 else 0)) ↔
      tripleFactorRegion X one r t := by
  have hrt' := Nat.pow_le_pow_left hrt.le 16
  have htu' := Nat.pow_le_pow_left htu.le 16
  have hrt'' := Nat.pow_le_pow_left hrt.le 200
  have htu'' := Nat.pow_le_pow_left htu.le 200
  cases one <;> by_cases h₁ : r^16 < (cap X)^5 <;> by_cases h₂ : t^16 < (cap X)^5 <;>
    by_cases h₃ : u^16 < (cap X)^5 <;> simp [hf,marks,h₁,h₂,h₃,tripleFactorRegion] <;> omega

private theorem triple_data {X n : ℕ} {v : Window X} {Q c : ℕ} {one : Bool}
    (hn : n ∈ rawTriplePool v Q c one) : ∃ r t u, factors n = [r,t,u] ∧
    r.Prime ∧ t.Prime ∧ u.Prime ∧ r<t ∧ t<u ∧ r*t*u=companion n ∧ tripleFactorRegion X one r t := by
  obtain ⟨_,_,nodup,hrough,hlen,hm⟩ := mem_filter.mp hn
  obtain ⟨r,t,u,hf⟩ := List.length_eq_three.mp hlen
  have hsort := (Nat.primeFactorsList_sorted (companion n)).pairwise
  change (factors n).Pairwise (· ≤ ·) at hsort
  have hrt : r ≤ t := (by simpa [hf] using hsort : (r ≤ t ∧ r ≤ u) ∧ t ≤ u).1.1
  have htu : t ≤ u := (by simpa [hf] using hsort : (r ≤ t ∧ r ≤ u) ∧ t ≤ u).2
  have hne : (r ≠ t ∧ r ≠ u) ∧ t ≠ u := by simpa [hf] using nodup
  have hrt' := lt_of_le_of_ne hrt hne.1.1
  have htu' := lt_of_le_of_ne htu hne.2
  have hprime (p : ℕ) (h : p ∈ factors n) := Nat.prime_of_mem_primeFactorsList h
  have hprod := Nat.prod_primeFactorsList (n:=companion n) (by simp [companion])
  change (factors n).prod = companion n at hprod
  refine ⟨r,t,u,hf,hprime _ (by simp [hf]),hprime _ (by simp [hf]),hprime _ (by simp [hf]),
    hrt',htu',by simpa [hf,Nat.mul_assoc] using hprod,(triple_region_iff one hf hrt' htu').mp ⟨hrough,hm⟩⟩

/-- The surviving third prime in each ordered-factor fiber lies in an explicit
interval and a congruence to the fixed modulus 2Q. -/
noncomputable def thirdPrimeRows {X : ℕ} (v : Window X) (Q c : ℕ) (one : Bool) (r t : ℕ) : Finset ℕ := by
  classical
  exact (Ioc ((2*v.lo+1)/(r*t)) ((2*v.hi+1)/(r*t))).filter fun u =>
    r.Prime ∧ t.Prime ∧ u.Prime ∧ r<t ∧ t<u ∧ tripleFactorRegion X one r t ∧ r*t*u ≡ 2*c+1 [MOD 2*Q]

private theorem third_data {X n : ℕ} {v : Window X} {Q c : ℕ} {one : Bool}
    (hn : n ∈ rawTriplePool v Q c one) : ∃ r t u, factors n = [r,t,u] ∧ u ∈ thirdPrimeRows v Q c one r t := by
  classical
  obtain ⟨r,t,u,hf,hr,ht,hu,hrt,htu,hprod,hreg⟩ := triple_data hn
  obtain ⟨hin,hmod,_⟩ := mem_filter.mp hn
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hin
  have hclass : n ≡ c [MOD Q] := by change n%Q=c%Q; rw [←hmod,Nat.mod_mod]
  have hclass' := (hclass.mul_left' 2).add_right 1
  have hrt0 := Nat.mul_pos hr.pos ht.pos
  refine ⟨r,t,u,hf,mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hrt0).mpr ?_,
    (Nat.le_div_iff_mul_le hrt0).mpr ?_⟩,hr,ht,hu,hrt,htu,hreg,?_⟩⟩
  · rw [Nat.mul_comm u,hprod]; unfold companion; omega
  · rw [Nat.mul_comm u,hprod]; unfold companion; omega
  · simpa only [hprod,companion] using hclass'

private theorem from_third {X r t u : ℕ} {v : Window X} {Q c : ℕ} {one : Bool} (hcl : c<Q)
    (h : u ∈ thirdPrimeRows v Q c one r t) :
    ∃ n ∈ rawTriplePool v Q c one, factors n = [r,t,u] := by
  classical
  obtain ⟨hi,hr,ht,hu,hrt,htu,hreg,hm⟩ := mem_filter.mp h
  have hmul := Nat.mul_pos hr.pos ht.pos
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
  have hlow := (Nat.div_lt_iff_lt_mul hmul).mp hlo
  have hhigh := (Nat.le_div_iff_mul_le hmul).mp hhi
  rw [Nat.mul_comm u] at hlow hhigh
  let n := (r*t*u)/2
  have hodd := hm.of_dvd (show 2 ∣ 2*Q by simp)
  change (r*t*u)%2 = (2*c+1)%2 at hodd
  have heq : r*t*u = companion n := by dsimp [n,companion]; omega
  have hf := triple_sorted hr ht hu hrt htu heq
  have hreg' := (triple_region_iff one hf hrt htu).mpr hreg
  rw [heq] at hm
  have hm' := Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) (Nat.ModEq.add_right_cancel' 1 hm)
  have hres : n%Q = c := Eq.trans hm' (Nat.mod_eq_of_lt hcl)
  change r*t*u=2*n+1 at heq
  refine ⟨n,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hres,by simp [hf,hrt.ne,(hrt.trans htu).ne,htu.ne],
    hreg'.1,by simp [hf],hreg'.2⟩,hf⟩

private def firstPair (n : ℕ) := ((factors n)[0]!, (factors n)[1]!)

private theorem third_fiber_card {X : ℕ} (v : Window X) (Q c : ℕ) (one : Bool) (hcl : c<Q) (r t : ℕ) :
    ((rawTriplePool v Q c one).filter (fun n => firstPair n = (r,t))).card = (thirdPrimeRows v Q c one r t).card := by
  classical
  apply card_bij (fun n _ => (factors n)[2]!)
  · intro n hn
    obtain ⟨hrow,hkey⟩ := mem_filter.mp hn
    obtain ⟨r',t',u,hf,hu⟩ := third_data hrow
    have hk : r'=r ∧ t'=t := by simpa [firstPair,hf] using hkey
    simpa [hf,hk.1,hk.2] using hu
  · intro n hn m hm he
    obtain ⟨rr,t',u,hf,_⟩ := third_data (mem_filter.mp hn).1
    obtain ⟨ss,s',w,hg,_⟩ := third_data (mem_filter.mp hm).1
    have hkey := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
    have he1 : rr=ss ∧ t'=s' := by simpa [firstPair,hf,hg] using hkey
    have he2 : u=w := by simpa [hf,hg] using he
    have hf' : factors n = factors m := by rw [hf,hg,he1.1,he1.2,he2]
    have hq := Nat.eq_of_perm_primeFactorsList (by simp [companion] : companion n ≠ 0)
      (by simp [companion] : companion m ≠ 0) (List.Perm.of_eq hf')
    unfold companion at hq
    omega
  · intro u hu
    obtain ⟨n,hn,hf⟩ := from_third hcl hu
    exact ⟨n,mem_filter.mpr ⟨hn,by simp [firstPair,hf]⟩,by simp [hf]⟩

/-- Exact raw mass as an ordered double sum of ordinary one-prime counts.
The third factor is restricted by the window and ordering even at its boundary. -/
theorem rawTriplePool_card_sum_third {X : ℕ} (v : Window X) (Q c : ℕ) (one : Bool) (hcl : c<Q) :
    (rawTriplePool v Q c one).card = ∑ r ∈ range (cap X+1), ∑ t ∈ range (cap X+1),
      (thirdPrimeRows v Q c one r t).card := by
  classical
  let S := range (cap X+1)
  have hmap : ∀ n ∈ rawTriplePool v Q c one, firstPair n ∈ S ×ˢ S := by
    intro n hn
    obtain ⟨r,t,u,hf,_⟩ := third_data hn
    have hi := (mem_Ioc.mp (mem_filter.mp hn).1).2
    have hncap : companion n ≤ cap X := by unfold companion cap; have h := v.right; omega
    have hbound (p : ℕ) (hp : p ∈ factors n) := (Nat.le_of_mem_primeFactorsList hp).trans hncap
    have hr := hbound r (by simp [hf])
    have ht := hbound t (by simp [hf])
    simp [firstPair,hf,S,hr,ht]
  rw [card_eq_sum_card_fiberwise hmap, sum_product]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro t _
  exact third_fiber_card v Q c one hcl r t

/-- For every contributing first pair the possible third factors lie in exactly
one reduced class modulo 2Q. The modulus is fixed as the pair varies. -/
theorem third_prime_reduced_class {Q c r t : ℕ} (hQ : 0<Q) (hc : (2*c+1).Coprime Q)
    (hunit : (r*t).Coprime (2*Q)) : ∃ a < 2*Q, a.Coprime (2*Q) ∧
      ∀ u : ℕ, r*t*u ≡ 2*c+1 [MOD 2*Q] ↔ u ≡ a [MOD 2*Q] := by
  let M := 2*Q
  let k := r*t
  have hM : 0<M := by dsimp [M]; positivity
  have hϕ := Nat.totient_pos.mpr hM
  let inv := k^(M.totient-1)
  have hki : k*inv ≡ 1 [MOD M] := by
    have he : k*inv = k^M.totient := by
      dsimp only [inv]; rw [←pow_succ',Nat.sub_add_cancel hϕ]
    rw [he]
    exact Nat.ModEq.pow_totient hunit
  have h2 : (2*c+1).Coprime 2 := by rw [Nat.add_comm, Nat.coprime_add_mul_left_left]; simp
  have htarget := Nat.coprime_mul_iff_right.mpr ⟨h2,hc⟩
  let a := (inv*(2*c+1))%M
  have ha : a ≡ inv*(2*c+1) [MOD M] := Nat.mod_modEq _ _
  have hku : k*a ≡ 2*c+1 [MOD M] := by
    exact (ha.mul_left k).trans (by simpa [Nat.mul_assoc] using hki.mul_right (2*c+1))
  have har : a.Coprime M := by
    have hh : (k*a).Coprime M := by change Nat.gcd _ _ = 1; rw [hku.gcd_eq]; exact htarget
    exact (Nat.coprime_mul_iff_left.mp hh).2
  refine ⟨a,Nat.mod_lt _ hM,har,fun u => ⟨fun h => ?_,fun h => ?_⟩⟩
  · exact Nat.ModEq.cancel_left_of_coprime hunit.symm (h.trans hku.symm)
  · exact (h.mul_left k).trans hku

theorem thirdPrimeRows_class_of_admissible {X Q c r t : ℕ} (v : Window X) (one : Bool)
    (hQ : 0<Q) (hc : (2*c+1).Coprime Q) (hr : r.Prime) (ht : t.Prime) (hrt : r<t)
    (hreg : tripleFactorRegion X one r t) (hunit : (r*t).Coprime (2*Q)) :
    ∃ a < 2*Q, a.Coprime (2*Q) ∧ thirdPrimeRows v Q c one r t =
      (Ioc (max t ((2*v.lo+1)/(r*t))) ((2*v.hi+1)/(r*t))).filter
        (fun u => u.Prime ∧ u ≡ a [MOD 2*Q]) := by
  classical
  obtain ⟨a,ha,hc',hres⟩ := third_prime_reduced_class hQ hc hunit
  refine ⟨a,ha,hc',?_⟩
  ext u
  simp only [thirdPrimeRows,mem_filter,mem_Ioc,max_lt_iff,hr,ht,hrt,hreg,true_and,hres]
  tauto

/-- A nonempty fiber has no nonunit loss at the original fixed progression modulus.
Its raw mass is exactly an ordinary prime-in-progression count, with the sorting
boundary included in the lower endpoint. -/
theorem thirdPrimeRows_eq_prime_progression {X Q c r t : ℕ} (v : Window X) (one : Bool)
    (hQ : 0<Q) (hc : (2*c+1).Coprime Q) (hne : (thirdPrimeRows v Q c one r t).Nonempty) :
    ∃ a < 2*Q, a.Coprime (2*Q) ∧ thirdPrimeRows v Q c one r t =
      (Ioc (max t ((2*v.lo+1)/(r*t))) ((2*v.hi+1)/(r*t))).filter
        (fun u => u.Prime ∧ u ≡ a [MOD 2*Q]) := by
  classical
  obtain ⟨w,hw⟩ := hne
  obtain ⟨_,hr,ht,_,hrt,_,hreg,hm⟩ := mem_filter.mp hw
  have h2 : (2*c+1).Coprime 2 := by rw [Nat.add_comm, Nat.coprime_add_mul_left_left]; simp
  have htarget := Nat.coprime_mul_iff_right.mpr ⟨h2,hc⟩
  have hunit' : (r*t*w).Coprime (2*Q) := by change Nat.gcd _ _ = 1; rw [hm.gcd_eq]; exact htarget
  exact thirdPrimeRows_class_of_admissible v one hQ hc hr ht hrt hreg (Nat.coprime_mul_iff_left.mp hunit').1

/-- Replacing the raw mass coprime to each auxiliary modulus by the full raw
mass costs a power saving for both triple cohorts, with the actual squarefree
divisor-square weights used by the Selberg sieve. -/
theorem rawTriplePool_nonunit_power {X : ℕ} (v : Window X) (Q c : ℕ) (one : Bool)
    (D : ℕ) (hD : 1 ≤ D) (hcap : D ≤ cap X) :
    (∑ d ∈ Ioc 0 D, |SGSwitchWeightEnvelope.weight d| *
      (∑ n ∈ rawTriplePool v Q c one, if (companion n).Coprime d then (0:ℝ) else 1)) ≤
      252*((rawTriplePool v Q c one).card : ℝ)*SGSwitchWeightEnvelope.envelopeConstant *
        (cap X:ℝ)^(-(13/800):ℝ) := by
  classical
  let pool := rawTriplePool v Q c one
  let R (n : ℕ) := (factors n)[0]!
  let S (n : ℕ) := (factors n)[1]!
  let T (n : ℕ) := (factors n)[2]!
  let Z := (cap X:ℝ)^(19/200:ℝ)
  have rough (n p : ℕ) (hn : n ∈ pool) (hp : p ∈ factors n) : Z ≤ (p:ℝ) := by
    have hh := (mem_filter.mp hn).2.2.2.1 p hp
    apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (by positivity) _) (by positivity) (by norm_num : (0:ℝ)<200)).mp
    rw [←Real.rpow_mul (by positivity), show (19/200:ℝ)*200=19 by norm_num]
    exact_mod_cast hh
  have hdata (n : ℕ) (hn : n ∈ pool) : companion n = R n*S n*T n ∧
      (R n).Prime ∧ (S n).Prime ∧ (T n).Prime ∧ Z≤(R n:ℝ) ∧ Z≤(S n:ℝ) ∧ Z≤(T n:ℝ) := by
    obtain ⟨r,t,u,hf,hr,ht,hu,_,_,he,_⟩ := triple_data hn
    simpa [R,S,T,hf] using (show companion n=r*t*u ∧ r.Prime ∧ t.Prime ∧ u.Prime ∧ Z≤(r:ℝ) ∧ Z≤(t:ℝ) ∧ Z≤(u:ℝ) from
      ⟨he.symm,hr,ht,hu,rough n r hn (by simp [hf]),rough n t hn (by simp [hf]),rough n u hn (by simp [hf])⟩)
  have h₁ := SGSwitchWeightEnvelope.nonunit_loss_at_scale pool (fun n => R n*S n) R S D (cap X) hD (by exact_mod_cast hcap)
    (by intro n hn; obtain ⟨_,hr,hs,_,hZr,hZs,_⟩ := hdata n hn; exact ⟨rfl,hr,hs,hZr,hZs⟩)
  have h₂ := SGSwitchWeightEnvelope.nonunit_loss_at_scale pool (fun n => T n*T n) T T D (cap X) hD (by exact_mod_cast hcap)
    (by intro n hn; obtain ⟨_,_,_,ht,_,_,hZt⟩ := hdata n hn; exact ⟨rfl,ht,ht,hZt,hZt⟩)
  have hs (d n : ℕ) (hn : n ∈ pool) : (if (companion n).Coprime d then (0:ℝ) else 1) ≤
      (if (R n*S n).Coprime d then 0 else 1)+(if (T n*T n).Coprime d then 0 else 1) := by
    have he : (R n*S n*T n).Coprime d ↔ (R n*S n).Coprime d ∧ (T n).Coprime d := Nat.coprime_mul_iff_left
    have he' : (T n*T n).Coprime d ↔ (T n).Coprime d := by simp [Nat.coprime_mul_iff_left]
    simp only [(hdata n hn).1,he,he']
    split_ifs <;> norm_num
    tauto
  change (∑ d ∈ Ioc 0 D, |SGSwitchWeightEnvelope.weight d| * (∑ n ∈ pool, _)) ≤ _
  calc
    _ ≤ ∑ d ∈ Ioc 0 D, |SGSwitchWeightEnvelope.weight d| * (∑ n ∈ pool,
      ((if (R n*S n).Coprime d then (0:ℝ) else 1)+(if (T n*T n).Coprime d then 0 else 1))) := by
        exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (sum_le_sum (hs d)) (abs_nonneg _)
    _ = _ := by simp only [sum_add_distrib,mul_add]
    _ ≤ _ := (add_le_add h₁ h₂).trans_eq (by ring)

end SGDirectRosser

#print axioms SGDirectRosser.rawTriplePool_card_sum_third
#print axioms SGDirectRosser.third_prime_reduced_class
#print axioms SGDirectRosser.thirdPrimeRows_eq_prime_progression
#print axioms SGDirectRosser.rawTriplePool_nonunit_power

namespace SGDirectRosser

open Finset Filter Real SophieGermain Chen.BombieriVinogradov

private theorem fixed_theta_uniform (M : ℕ) (hM : 0<M) (A : ℝ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ y : ℕ in atTop, ∀ a : ℕ, a.Coprime M →
      |progressionTheta y M a - (y:ℝ)/M.totient| ≤ C*y/(log y)^A := by
  obtain ⟨B,C,hB,hC,ht⟩ := thetaStatement_reduced_errors (thetaStatement_of_statement bombieriVinogradov) A hA
  refine ⟨C,hC,?_⟩
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hs := ((isLittleO_log_rpow_rpow_atTop B (by norm_num : (0:ℝ)<1/2)).comp_tendsto tendsto_natCast_atTop_atTop).bound (inv_pos.mpr hMr)
  filter_upwards [hs,ht,eventually_ge_atTop (2:ℕ)] with y hy h hb
  intro a ha
  have hp := log_pos (by exact_mod_cast (show 1<y by omega) : (1:ℝ)<y)
  have hbound : (M:ℝ) ≤ sqrt y/(log y)^B := by
    apply (le_div_iff₀ (rpow_pos_of_pos hp _)).2
    change ‖(log (y:ℝ))^B‖ ≤ (M:ℝ)⁻¹*‖(y:ℝ)^(1/2:ℝ)‖ at hy
    rw [norm_of_nonneg (rpow_nonneg hp.le _),norm_of_nonneg (rpow_nonneg (by positivity) _), ←div_eq_inv_mul] at hy
    rw [sqrt_eq_rpow,mul_comm]
    exact (le_div_iff₀ hMr).mp hy
  have hh := h M hbound (fun _ => a)
  have hsingle := Finset.single_le_sum (s:=Icc 1 M) (f:=fun m => reducedThetaError y m a)
    (fun m _ => reducedThetaError_nonneg y m a) (mem_Icc.mpr ⟨hM,le_rfl⟩)
  have hh' := hsingle.trans hh
  change (if a.Coprime M then |progressionTheta y M a - (y:ℝ)/M.totient| else 0) ≤ _ at hh'
  rwa [if_pos ha] at hh'

private theorem theta_window_fiber (lo hi M a : ℕ) (h : lo ≤ hi) :
    (∑ u ∈ (Ioc lo hi).filter (fun u => u.Prime ∧ u ≡ a [MOD M]), log (u:ℝ)) =
      progressionTheta hi M a - progressionTheta lo M a := by
  classical
  have hsub : Icc 1 lo ⊆ Icc 1 hi := Icc_subset_Icc_right h
  have hset : Icc 1 hi \ Icc 1 lo = Ioc lo hi := by
    ext n
    rw [Finset.mem_sdiff]
    simp only [mem_Icc,mem_Ioc]
    omega
  rw [sum_filter,progressionTheta,progressionTheta,eq_sub_iff_add_eq,← hset, sum_sdiff hsub]

/-- Fixed-progression PNT with arbitrary logarithmic savings at the two actual
endpoints of every ordered third-prime fiber, uniformly in its first two primes.
The endpoint logs convert its prime-weight sum to the ordinary raw cardinality. -/
theorem thirdPrimeRows_pnt_bounds (Q c : ℕ) (hQ : 0<Q) (hc : (2*c+1).Coprime Q) (A : ℝ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ {X : ℕ} (v : Window X) (one : Bool) (r t : ℕ),
    let L := max t ((2*v.lo+1)/(r*t)); let H := (2*v.hi+1)/(r*t)
    let S := thirdPrimeRows v Q c one r t
    N ≤ L → L ≤ H → r.Prime → t.Prime → r<t → tripleFactorRegion X one r t → (r*t).Coprime (2*Q) →
    let T := ((H-L : ℕ):ℝ)/(2*Q).totient
    let E := C*H/(log H)^A + C*L/(log L)^A
    log L*S.card ≤ T+E ∧ T-E ≤ log H*S.card := by
  obtain ⟨C,hC,h⟩ := fixed_theta_uniform (2*Q) (by positivity) A hA
  obtain ⟨N,h⟩ := eventually_atTop.mp h
  refine ⟨C,hC,max N 2,?_⟩
  intro X v one r t L H S hL hLH hr ht hrt hreg hunit T E
  obtain ⟨a,_,ha,hS⟩ := thirdPrimeRows_class_of_admissible v one hQ hc hr ht hrt hreg hunit
  change S = (Ioc L H).filter (fun u => u.Prime ∧ u ≡ a [MOD 2*Q]) at hS
  have hI {u : ℕ} (hu : u∈S) : L<u ∧ u≤H := mem_Ioc.mp (mem_filter.mp (hS ▸ hu)).1
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0<L by omega)
  have lo := abs_le.mp (h L (by omega) a ha)
  have hi := abs_le.mp (h H (by omega) a ha)
  have hθ : (∑ u ∈ S, log (u:ℝ)) = progressionTheta H (2*Q) a - progressionTheta L (2*Q) a := by
    rw [hS,theta_window_fiber L H (2*Q) a hLH]
  have hlow : log L*S.card ≤ ∑ u ∈ S, log (u:ℝ) := by
    calc _ = ∑ _ ∈ S, log (L:ℝ) := by simp [mul_comm]
         _ ≤ _ := sum_le_sum fun u hu => log_le_log hp (by exact_mod_cast (hI hu).1.le)
  have hhi : (∑ u ∈ S, log (u:ℝ)) ≤ log H*S.card := by
    calc _ ≤ ∑ _ ∈ S, log (H:ℝ) := sum_le_sum fun u hu => log_le_log (hp.trans (by exact_mod_cast (hI hu).1)) (by exact_mod_cast (hI hu).2)
         _ = _ := by simp [mul_comm]
  change log L*S.card ≤ ((H-L:ℕ):ℝ)/(2*Q).totient + _ ∧ ((H-L:ℕ):ℝ)/(2*Q).totient - _ ≤ log H*S.card
  rw [Nat.cast_sub hLH,sub_div]
  dsimp only [E]
  constructor <;> linarith only [lo.1,lo.2,hi.1,hi.2,hlow,hhi,hθ]

end SGDirectRosser

#print axioms SGDirectRosser.thirdPrimeRows_pnt_bounds

namespace SGTripleDistribution

open Finset Filter Real SophieGermain Chen.BombieriVinogradov

/-- The two triple populations use k=0 and k=1. -/
def FactorsAt (X k n : ℕ) : Prop :=
  n.primeFactorsList.Nodup ∧ (∀ r ∈ n.primeFactorsList,(cap X)^19 ≤ r^200) ∧
  n.primeFactorsList.length = 3 ∧ (n.primeFactorsList.filter (fun r => decide (r^16<(cap X)^5))).length = k

instance (X k n : ℕ) : Decidable (FactorsAt X k n) := by unfold FactorsAt; infer_instance

def raw {X : ℕ} (v : Window X) (k : ℕ) : Finset ℕ :=
  (Ioc (2*v.lo+1) (2*v.hi+1)).filter (fun n => n%2=1 ∧ FactorsAt X k n)

def inputs {X : ℕ} (v : Window X) (Q c k : ℕ) : Finset ℕ :=
  (Ioc v.lo v.hi).filter (fun p => p%Q=c ∧ FactorsAt X k (2*p+1))

theorem original_one_count {X : ℕ} (v : Window X) (Q c : ℕ) :
    (counts v Q c).tripleOne = ((inputs v Q c 1).filter Nat.Prime).card := by
  classical
  change (∑ p ∈ rows v Q c, if (factors p).length=3 ∧ marks X p=1 then 1 else 0) = _
  rw [← sum_filter]
  suffices hh : (rows v Q c).filter (fun p => (factors p).length=3 ∧ marks X p=1) =
    (inputs v Q c 1).filter Nat.Prime by simp [hh]
  ext p
  simp only [rows,inputs,FactorsAt,mem_filter,factors,marks,companion]
  tauto

theorem original_zero_count {X : ℕ} (v : Window X) (Q c : ℕ) :
    (counts v Q c).tripleZero = ((inputs v Q c 0).filter Nat.Prime).card := by
  classical
  change (∑ p ∈ rows v Q c, if (factors p).length=3 ∧ marks X p=0 then 1 else 0) = _
  rw [← sum_filter]
  suffices hh : (rows v Q c).filter (fun p => (factors p).length=3 ∧ marks X p=0) =
    (inputs v Q c 0).filter Nat.Prime by simp [hh]
  ext p
  simp only [rows,inputs,FactorsAt,mem_filter,factors,marks,companion]
  tauto

/-- All the raw divisor counts use reduced residue classes of the same triple
population, before any primality condition is placed on the input p. -/
theorem divisor_progression {X Q c d : ℕ} (v : Window X) (k : ℕ) (hQ : 0<Q)
    (hd : 0<d) (hc : c<Q) (hcop : Q.Coprime d) (had : (2*c+1).Coprime Q) :
    ∃ a<2*(Q*d), a.Coprime (2*(Q*d)) ∧
      ((inputs v Q c k).filter (fun p => d ∣ p)).card =
        ((raw v k).filter (fun n => n ≡ a [MOD 2*(Q*d)])).card := by
  obtain ⟨a,ha,hred,heq⟩ := SGSwitchClass.reduced_progression hQ hd hcop had
  refine ⟨a,ha,hred,card_bij' (fun p _ => 2*p+1) (fun n _ => (n-1)/2) ?_ ?_ ?_ ?_⟩
  · intro p hp
    obtain ⟨hraw,hdp⟩ := mem_filter.mp hp
    obtain ⟨hI,hcl,ht⟩ := mem_filter.mp hraw
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hI
    have hm : p ≡ c [MOD Q] := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hc] using hcl
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by omega,ht⟩,
      (heq p).mp ⟨hm,hdp⟩⟩
  · intro n hn
    obtain ⟨hraw,hm⟩ := mem_filter.mp hn
    obtain ⟨hI,hodd,ht⟩ := mem_filter.mp hraw
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hI
    let p := (n-1)/2
    have hid : 2*p+1=n := by dsimp [p]; omega
    rw [← hid] at hm
    obtain ⟨hclass,hdiv⟩ := (heq p).mpr hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,
      by simpa [Nat.ModEq,Nat.mod_eq_of_lt hc] using hclass,
      by change FactorsAt X k (2*p+1); rw [hid]; exact ht⟩,hdiv⟩
  · intro p _; omega
  · intro n hn
    have hodd := (mem_filter.mp (mem_filter.mp hn).1).2.1
    omega

private theorem prime_multiple_weight (D r : ℕ) (h : r.Prime) {Z : ℝ} (hZ : 0<Z)
    (hr : Z≤r) :
    (∑ d ∈ Icc 1 D, if r∣d then (d.totient:ℝ)⁻¹ else 0) ≤ 2/Z*(harmonic D:ℝ)^2 := by
  have h0 : 0<(r:ℝ) := by exact_mod_cast h.pos
  have hφ : (0:ℝ)<r.totient := by exact_mod_cast Nat.totient_pos.mpr h.pos
  have h2 : (r:ℝ) ≤ 2*r.totient := by
    rw [Nat.totient_prime h]
    exact_mod_cast (show r ≤ 2*(r-1) by have := h.two_le; omega)
  calc
    _ = primitiveConductorWeight D r := by
      unfold primitiveConductorWeight
      apply sum_congr rfl
      intro d hd
      have hd0 : d ≠ 0 := by have := (mem_Icc.mp hd).1; omega
      simp [Nat.mem_divisors,hd0]
    _ ≤ (r.totient:ℝ)⁻¹*(harmonic D:ℝ)^2 :=
      primitiveConductorWeight_le_invTotient_mul_harmonic_sq D r h.pos
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← one_div,div_le_div_iff₀ hφ hZ]
      linarith

theorem raw_factors {X : ℕ} (v : Window X) (k n : ℕ) (hn : n ∈ raw v k) :
    ∃ a b c : ℕ, n=a*b*c ∧ a.Prime ∧ b.Prime ∧ c.Prime ∧
      (cap X:ℝ)^(19/200:ℝ) ≤ a ∧ (cap X:ℝ)^(19/200:ℝ) ≤ b ∧ (cap X:ℝ)^(19/200:ℝ) ≤ c := by
  obtain ⟨hI,_,_,hrough,hlen,_⟩ := mem_filter.mp hn
  obtain ⟨a,b,c,hl⟩ := List.length_eq_three.mp hlen
  have hfac (r : ℕ) (hr : r ∈ n.primeFactorsList) :
      r.Prime ∧ (cap X:ℝ)^(19/200:ℝ) ≤ r := by
    refine ⟨Nat.prime_of_mem_primeFactorsList hr,?_⟩
    apply (rpow_le_rpow_iff (rpow_nonneg (by positivity) _) (Nat.cast_nonneg r) (by norm_num : (0:ℝ)<200)).mp
    rw [← rpow_mul (by positivity),show (19/200:ℝ)*200=19 by norm_num]
    exact_mod_cast hrough r hr
  have hf₁ := hfac a (by simp [hl])
  have hf₂ := hfac b (by simp [hl])
  have hf₃ := hfac c (by simp [hl])
  refine ⟨a,b,c,?_,hf₁.1,hf₂.1,hf₃.1,hf₁.2,hf₂.2,hf₃.2⟩
  have h0 : n≠0 := by have := (mem_Ioc.mp hI).1; omega
  simpa [hl,mul_assoc] using (Nat.prod_primeFactorsList h0).symm

/-- An actual raw triple loses at most three harmonic-square tails when
passage from all products to reduced residues omits nonunits. -/
theorem one_nonunit {X : ℕ} (v : Window X) (k n D : ℕ) (hn : n ∈ raw v k) :
    (∑ d ∈ Icc 1 D, if n.Coprime d then 0 else (d.totient:ℝ)⁻¹) ≤
      6/(cap X:ℝ)^(19/200:ℝ) * (harmonic D:ℝ)^2 := by
  obtain ⟨a,b,c,hprod,ha,hb,hc,h₁,h₂,h₃⟩ := raw_factors v k n hn
  let Z := (cap X:ℝ)^(19/200:ℝ)
  have hZ : 0<Z := rpow_pos_of_pos (by unfold cap; positivity) _
  let w (d : ℕ) := (d.totient:ℝ)⁻¹
  have hs :
      (∑ d ∈ Icc 1 D, if n.Coprime d then 0 else w d) ≤
      ∑ d ∈ Icc 1 D, ((if a∣d then w d else 0)+(if b∣d then w d else 0)+(if c∣d then w d else 0)) := by
    apply sum_le_sum
    intro d _
    have hw : 0≤w d := by unfold w; positivity
    simp only [hprod,Nat.coprime_mul_iff_left,
      ha.coprime_iff_not_dvd,hb.coprime_iff_not_dvd,hc.coprime_iff_not_dvd]
    by_cases haD : a∣d <;> by_cases hbD : b∣d <;> by_cases hcD : c∣d <;>
      simp [haD,hbD,hcD] <;> linarith
  rw [sum_add_distrib,sum_add_distrib] at hs
  have hda := prime_multiple_weight D a ha hZ h₁
  have hdb := prime_multiple_weight D b hb hZ h₂
  have hdc := prime_multiple_weight D c hc hZ h₃
  change _ ≤ 6/Z*(harmonic D:ℝ)^2
  dsimp only [w] at hs
  calc
    _ ≤ _ := hs.trans (add_le_add (add_le_add hda hdb) hdc)
    _ = _ := by ring

theorem nonunit_sum {X : ℕ} (v : Window X) (k D : ℕ) :
    (∑ d ∈ Icc 1 D, (((raw v k).filter (fun n => ¬n.Coprime d)).card:ℝ)/d.totient) ≤
      ((raw v k).card:ℝ) * (6/(cap X:ℝ)^(19/200:ℝ) * (harmonic D:ℝ)^2) := by
  classical
  have hsum (d : ℕ) : (((raw v k).filter (fun n => ¬n.Coprime d)).card:ℝ)/d.totient =
      ∑ n ∈ raw v k, if n.Coprime d then 0 else (d.totient:ℝ)⁻¹ := by
    have hite (n : ℕ) : (if n.Coprime d then (0:ℝ) else (d.totient:ℝ)⁻¹) =
        (if ¬n.Coprime d then (d.totient:ℝ)⁻¹ else 0) := by by_cases h : n.Coprime d <;> simp [h]
    simp_rw [hite]; rw [← sum_filter]
    simp [div_eq_mul_inv]
  simp_rw [hsum]
  rw [sum_comm]
  exact (sum_le_sum (fun n hn => one_nonunit v k n D hn)).trans_eq (by simp)

private theorem clear_fixed {X Q : ℕ} (v : Window X) (k n : ℕ) (hQ : 0<Q)
    (hZ : ((2*Q:ℕ):ℝ)<(cap X:ℝ)^(19/200:ℝ)) (hn : n ∈ raw v k) : n.Coprime (2*Q) := by
  obtain ⟨a,b,c,hprod,ha,hb,hc,h₁,h₂,h₃⟩ := raw_factors v k n hn
  have unit (r : ℕ) (hr : r.Prime) (hr' : (cap X:ℝ)^(19/200:ℝ) ≤ r) : r.Coprime (2*Q) := by
    apply hr.coprime_iff_not_dvd.mpr
    intro hd
    have : 2*Q<r := by exact_mod_cast hZ.trans_le hr'
    exact this.not_ge (Nat.le_of_dvd (by omega) hd)
  simp only [hprod,Nat.coprime_mul_iff_left]
  exact ⟨⟨unit _ ha h₁,unit _ hb h₂⟩,unit _ hc h₃⟩

theorem dilated_nonunit_sum {X Q : ℕ} (v : Window X) (k D : ℕ) (hQ : 0<Q)
    (hZ : ((2*Q:ℕ):ℝ)<(cap X:ℝ)^(19/200:ℝ)) :
    (∑ d ∈ Icc 1 D, (((raw v k).filter (fun n => ¬n.Coprime (2*(Q*d)))).card:ℝ)/(2*(Q*d)).totient) ≤
      ((raw v k).card:ℝ) * (6/(cap X:ℝ)^(19/200:ℝ) * (harmonic D:ℝ)^2) := by
  classical
  apply le_trans _ (nonunit_sum v k D)
  apply sum_le_sum
  intro d hd
  have hd' : 0<d := (mem_Icc.mp hd).1
  have hmod : 0 < 2*(Q*d) := by positivity
  have hsum : (raw v k).filter (fun n => ¬n.Coprime (2*(Q*d))) = (raw v k).filter (fun n => ¬n.Coprime d) := by
    apply filter_congr
    intro n hn
    rw [← Nat.mul_assoc,Nat.coprime_mul_iff_right]
    have hunit := clear_fixed v k n hQ hZ hn
    tauto
  rw [hsum]
  apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.totient_pos.mpr hd')
  exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hmod) (Nat.totient_dvd_of_dvd (by simp [← Nat.mul_assoc] : d∣2*(Q*d)))

/-- An error majorant for the usual reduced-residue discrepancy, as in the
restricted prime-products Bombieri--Vinogradov theorem of Liu, Park and Song. -/
def BoundsReduced (S : Finset ℕ) (E : ℕ → ℝ) : Prop :=
  ∀ m a : ℕ, 0<m → a<m → a.Coprime m →
    |((S.filter (fun n => n ≡ a [MOD m])).card:ℝ) - ((S.filter (fun n => n.Coprime m)).card:ℝ)/m.totient| ≤ E m

/-- The original switched error is bounded by the restricted prime-product
discrepancies plus an explicit finite power-saving term. This works for
every subset of the sieve moduli coprime to Q. -/
theorem switched_error {X Q c : ℕ} (v : Window X) (k D : ℕ) (hQ : 0<Q) (hc : c<Q)
    (had : (2*c+1).Coprime Q) (hZ : ((2*Q:ℕ):ℝ)<(cap X:ℝ)^(19/200:ℝ))
    (s : Finset ℕ) (hs : s ⊆ Icc 1 D) (hcop : ∀d ∈ s,Q.Coprime d)
    (E : ℕ → ℝ) (hE : ∀m,0≤E m) (hbound : BoundsReduced (raw v k) E) :
    (∑ d ∈ s, |(((inputs v Q c k).filter (fun p => d∣p)).card:ℝ) - ((raw v k).card:ℝ)/(2*(Q*d)).totient|) ≤
      (∑ m ∈ Icc 1 (2*(Q*D)), E m) +
        ((raw v k).card:ℝ)*(6/(cap X:ℝ)^(19/200:ℝ)*(harmonic D:ℝ)^2) := by
  classical
  let L (d : ℕ) := (((raw v k).filter (fun n => ¬n.Coprime (2*(Q*d)))).card:ℝ)/(2*(Q*d)).totient
  have expand : (∑ d ∈ s, |(((inputs v Q c k).filter (fun p => d∣p)).card:ℝ) - ((raw v k).card:ℝ)/(2*(Q*d)).totient|) ≤
      ∑ d ∈ s, (E (2*(Q*d)) + L d) := by
    apply sum_le_sum
    intro d hd
    have hd' : 0<d := (mem_Icc.mp (hs hd)).1
    obtain ⟨a,ha,ha',hbij⟩ := divisor_progression v k hQ hd' hc (hcop d hd) had
    have h := hbound (2*(Q*d)) a (by positivity) ha ha'
    rw [hbij]
    have hcard := (raw v k).card_filter_add_card_filter_not (fun n => n.Coprime (2*(Q*d)))
    have hcard' : (((raw v k).filter (fun n => n.Coprime (2*(Q*d)))).card:ℝ) +
        (((raw v k).filter (fun n => ¬n.Coprime (2*(Q*d)))).card:ℝ) = ((raw v k).card:ℝ) := by exact_mod_cast hcard
    rw [← hcard',add_div]
    change |(_ - (_ + L d))| ≤ E (2*(Q*d)) + L d
    have hL : 0≤L d := by unfold L; positivity
    rw [abs_le] at h ⊢
    constructor <;> linarith
  have dilate : ∑ d ∈ s, E (2*(Q*d)) ≤ ∑ m ∈ Icc 1 (2*(Q*D)), E m := by
    let f (d : ℕ) := 2*(Q*d)
    have hinj : Set.InjOn f s := by
      intro d _ d' _ h
      exact Nat.eq_of_mul_eq_mul_left hQ (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h)
    have hsub : s.image f ⊆ Icc 1 (2*(Q*D)) := by
      intro m hm
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
      obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp (hs hd)
      exact mem_Icc.mpr ⟨Nat.mul_pos (by decide) (Nat.mul_pos hQ hd₁),Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Q hd₂)⟩
    change ∑ d ∈ s, E (f d) ≤ _
    rw [← sum_image hinj]
    exact sum_le_sum_of_subset_of_nonneg hsub (by intro m _ _; exact hE m)
  rw [sum_add_distrib] at expand
  exact expand.trans (add_le_add dilate ((sum_le_sum_of_subset_of_nonneg hs
    (by intro d _ _; change 0≤L d; unfold L; positivity)).trans (dilated_nonunit_sum v k D hQ hZ)))

open Chen.LinearSieve

noncomputable def switchedModel {X : ℕ} (v : Window X) (Q c k : ℕ) (P : Finset ℕ)
    (hp : ∀r ∈ P,r.Prime) (ho : ∀r ∈ P,2<r) : BoundingSieve :=
  { primeDifferenceSieve 0 P hp ho with
    support := inputs v Q c k
    weights := fun _ => 1
    weights_nonneg := fun _ => zero_le_one
    totalMass := ((raw v k).card:ℝ)/(2*Q).totient }

theorem switched_rosser_upper {X Q c : ℕ} (v : Window X) (k z D : ℕ) (level : ℝ)
    (hQ : 0<Q) (hc : c<Q) (had : (2*c+1).Coprime Q)
    (hZ : ((2*Q:ℕ):ℝ)<(cap X:ℝ)^(19/200:ℝ)) (P : Finset ℕ)
    (hp : ∀r ∈ P,r.Prime) (ho : ∀r ∈ P,2<r) (hz : ∀r ∈ P,r<z) (hlo : z≤v.lo)
    (hcop : (2*Q).Coprime (∏ r ∈ P,r)) (hl : 1<level) (hD : level ≤ D)
    (E : ℕ → ℝ) (hE : ∀m,0≤E m) (hbound : BoundsReduced (raw v k) E) :
    (((inputs v Q c k).filter Nat.Prime).card:ℝ) ≤
      ((raw v k).card:ℝ)/(2*Q).totient * rosserEval P primeDensity z true level +
      ((∑ m ∈ Icc 1 (2*(Q*D)), E m) + ((raw v k).card:ℝ)*(6/(cap X:ℝ)^(19/200:ℝ)*(harmonic D:ℝ)^2)) := by
  classical
  let S := switchedModel v Q c k P hp ho
  let err (d : ℕ) := |(((inputs v Q c k).filter (fun p => d∣p)).card:ℝ) - ((raw v k).card:ℝ)/(2*(Q*d)).totient|
  have hrem (d : ℕ) (hd : d ∈ S.prodPrimes.divisors) : |S.rem d| ≤ err d := by
    have hdiv : d ∣ ∏ r ∈ P,r := (Nat.mem_divisors.mp hd).1
    have hdis := hcop.of_dvd_right hdiv
    have hm : S.multSum d = (((inputs v Q c k).filter (fun p => d∣p)).card:ℝ) := by
      change (∑ p ∈ inputs v Q c k, if d∣p then (1:ℝ) else 0) = _
      rw [← sum_filter]; simp
    rw [BoundingSieve.rem,hm]
    change |_ - primeDensity d * (((raw v k).card:ℝ)/(2*Q).totient)| ≤ _
    unfold err
    rw [← Nat.mul_assoc,Nat.totient_mul hdis]
    simp [div_eq_mul_inv,mul_comm,mul_assoc]
  have h := (rosser_sieve_bounds_of_divisor_remainders S P hp rfl z hz level hl D hD err
    (fun d hd _ => hrem d hd)).2
  have he := switched_error v k D hQ hc had hZ (S.prodPrimes.divisors.filter (fun d => d≤D)) (by
    intro d hd
    obtain ⟨hm,hb⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm,hb⟩) (by
    intro d hd
    have hdiv : d ∣ ∏ r ∈ P,r := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    exact (hcop.of_dvd_right hdiv).of_dvd_left (by simp)) E hE hbound
  have hsum : S.siftedSum = (((inputs v Q c k).filter (fun p => (∏ r ∈ P,r).Coprime p)).card:ℝ) := by
    change (∑ p ∈ inputs v Q c k, if (∏ r ∈ P,r).Coprime p then (1:ℝ) else 0) = _
    rw [← sum_filter]; simp
  have hsub : (inputs v Q c k).filter Nat.Prime ⊆ (inputs v Q c k).filter (fun p => (∏ r ∈ P,r).Coprime p) := by
    intro p hmem
    obtain ⟨hmem,hprime⟩ := mem_filter.mp hmem
    have hlarge := (mem_Ioc.mp (mem_filter.mp hmem).1).1
    apply mem_filter.mpr ⟨hmem,Nat.coprime_prod_left_iff.mpr ?_⟩
    intro r hr
    apply Nat.Coprime.symm
    apply hprime.coprime_iff_not_dvd.mpr
    intro hdiv
    have hp_le := Nat.le_of_dvd (hp r hr).pos hdiv
    have hrlt := hz r hr
    omega
  rw [hsum] at h
  exact (show (((inputs v Q c k).filter Nat.Prime).card:ℝ) ≤ _ by exact_mod_cast card_le_card hsub).trans
    (h.trans (_root_.add_le_add le_rfl he))

end SGTripleDistribution

#print axioms SGTripleDistribution.divisor_progression
#print axioms SGTripleDistribution.one_nonunit
#print axioms SGTripleDistribution.nonunit_sum
#print axioms SGTripleDistribution.dilated_nonunit_sum
#print axioms SGTripleDistribution.switched_error
#print axioms SGTripleDistribution.switched_rosser_upper

namespace SGDirectRosser

open Real Filter Set MeasureTheory Chen Chen.LinearSieve
open scoped Topology Interval

/-- The first-factor profile after integration over the ordered second factor
from exponent l to (1-a)/2. -/
noncomputable def tripleInnerProfile (a l : ℝ) := log ((1-a-l)/l)/(1-a)

theorem triple_inner_integral {a l : ℝ} (hl : 0<l) (his : l≤(1-a)/2) :
    (∫ b : ℝ in l..((1-a)/2), (1/(1-a-b))/b) = tripleInnerProfile a l := by
  let f (b : ℝ) := (log b - log (1-a-b))/(1-a)
  have ha : 0 < 1-a := by linarith
  have hderiv (b : ℝ) (hb : b∈uIcc l ((1-a)/2)) : HasDerivAt f ((1/(1-a-b))/b) b := by
    rw [uIcc_of_le his] at hb
    have hb0 := hl.trans_le hb.1
    have hgap : 0<1-a-b := by linarith [hb.2]
    have hsub : HasDerivAt (fun x : ℝ => 1-a-x) (-1) b := by simpa using (hasDerivAt_id b).const_sub (1-a)
    have hnum := (hasDerivAt_log hb0.ne').sub (hsub.log hgap.ne')
    convert! hnum.div_const (1-a) using 1
    simp
    field_simp
    ring
  have hc : ContinuousOn (fun b : ℝ => (1/(1-a-b))/b) (uIcc l ((1-a)/2)) := by
    rw [uIcc_of_le his]
    fun_prop (disch := intro b hb; first | linarith [hb.1,hb.2] | positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable]
  dsimp [f,tripleInnerProfile]
  rw [show 1-a-(1-a)/2=(1-a)/2 by ring,sub_self,zero_div,zero_sub,
    log_div (by linarith : 1-a-l ≠ 0) hl.ne']
  ring

private noncomputable def innerPrimeWeight (x a t : ℝ) := 1/(1-a-normalizedLog x t)

private theorem innerPrimeWeight_deriv {x a t : ℝ} (ht : 0<t) (hgap : 0<1-a-normalizedLog x t) :
    HasDerivAt (innerPrimeWeight x a) ((1/(t*log x))/(1-a-normalizedLog x t)^2) t := by
  have h := ((hasDerivAt_normalizedLog_pos x t ht).const_sub (1-a)).inv hgap.ne'
  change HasDerivAt (fun i : ℝ => 1/(1-a-normalizedLog x i)) _ t
  simpa only [one_div,Pi.inv_def,neg_neg] using h

private theorem normalizedLog_between {x t l u : ℝ} (hx : 1<x) (ht : t∈Icc (x^l) (x^u)) :
    l ≤ normalizedLog x t ∧ normalizedLog x t ≤ u := by
  have hx0 := zero_lt_one.trans hx
  have ht0 := (rpow_pos_of_pos hx0 l).trans_le ht.1
  have h1 := log_le_log (rpow_pos_of_pos hx0 _) ht.1
  have h2 := log_le_log ht0 ht.2
  rw [log_rpow hx0] at h1 h2
  exact ⟨(le_div_iff₀ (log_pos hx)).mpr h1,(div_le_iff₀ (log_pos hx)).mpr h2⟩

/-- Uniform weighted reciprocal-prime summation on the exact ordered interval
for the second prime. The lower exponent can be the first prime's exponent or
the fixed marking threshold. -/
theorem uniform_triple_inner_prime_sum {b : ℝ} (hb : 0<b) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ x : ℝ in atTop, ∀ a l : ℝ, a ≤ 1/3 → b≤l → l≤(1-a)/2 →
      |(∑ p ∈ Finset.Ioc ⌊x^l⌋₊ ⌊x^((1-a)/2)⌋₊ with p.Prime,
        (1/(1-a-normalizedLog x p))*(p:ℝ)⁻¹) - tripleInnerProfile a l| ≤ ε := by
  filter_upwards [eventually_uniform_error_above_rpow hb (show 0<ε/6 by positivity),
    eventually_gt_atTop (1:ℝ)] with x hE hx
  intro a l ha hb' hsort
  let u := (1-a)/2
  have hx0 := zero_lt_one.trans hx
  have hxlog := log_pos hx
  have hl := hb.trans_le hb'
  have h1 := one_lt_rpow hx hl
  have hbounds := rpow_le_rpow_of_exponent_le hx.le hsort
  have gap {t : ℝ} (ht : t∈Icc (x^l) (x^u)) : 0<1-a-normalizedLog x t := by
    have h := (normalizedLog_between hx ht).2
    dsimp [u] at h
    linarith
  have tpos {t : ℝ} (ht : t∈Icc (x^l) (x^u)) := (rpow_pos_of_pos hx0 l).trans_le ht.1
  have hd (t : ℝ) (ht : t∈Icc (x^l) (x^u)) := innerPrimeWeight_deriv (tpos ht) (gap ht)
  have hc : ContinuousOn (fun t : ℝ => (1/(t*log x))/(1-a-normalizedLog x t)^2) (Icc (x^l) (x^u)) := by
    intro t ht
    have ht0 := tpos ht
    have hg := gap ht
    have hz := (hasDerivAt_normalizedLog_pos x t ht0).continuousAt
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hI : IntegrableOn (deriv (innerPrimeWeight x a)) (Icc (x^l) (x^u)) :=
    (hc.congr fun t ht => (hd t ht).deriv).integrableOn_Icc
  have hlow : 0 ≤ innerPrimeWeight x a (x^l) := by
    exact one_div_nonneg.mpr (gap (left_mem_Icc.mpr hbounds)).le
  have hup : 0 ≤ innerPrimeWeight x a (x^u) := by
    exact one_div_nonneg.mpr (gap (right_mem_Icc.mpr hbounds)).le
  have herr := abs_primeReciprocal_abel_error_le h1 hbounds (show 0≤ε/6 by positivity) (innerPrimeWeight x a)
    (fun t ht => (hd t ht).differentiableAt) hI
    (fun t ht => hE t ((rpow_le_rpow_of_exponent_le hx.le hb').trans ht.1)) hlow hup
    (by intro t ht; rw [(hd t (Ioc_subset_Icc_self ht)).deriv]; positivity [tpos (Ioc_subset_Icc_self ht), log_pos hx])
  have hcalc := integral_normalizedLog_weight x l u hx hl hsort (fun v => 1/(1-a-v))
  change (∫ t in Ioc (x^l) (x^u), innerPrimeWeight x a t/(t*log t)) = _ at hcalc
  rw [hcalc,triple_inner_integral hl hsort] at herr
  have hmax : innerPrimeWeight x a (x^u) ≤ 3 := by
    unfold innerPrimeWeight
    rw [normalizedLog_rpow x u hx]
    dsimp [u]
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  exact herr.trans (by nlinarith [mul_le_mul_of_nonneg_left hmax (show 0≤2*(ε/6) by positivity)])

end SGDirectRosser

#print axioms SGDirectRosser.triple_inner_integral
#print axioms SGDirectRosser.uniform_triple_inner_prime_sum

namespace SGDirectRosser

open Real Filter Set MeasureTheory Chen Chen.LinearSieve
open scoped Topology Interval

private noncomputable def zeroOuter (a : ℝ) := (log (1-2*a)-log a)/(1-a)
private noncomputable def zeroDeriv (a : ℝ) :=
  (((-2)/(1-2*a)-1/a)*(1-a)+(log (1-2*a)-log a))/(1-a)^2

private theorem zeroOuter_deriv {a : ℝ} (ha : 5/16≤a) (ha' : a≤1/3) :
    HasDerivAt zeroOuter (zeroDeriv a) a := by
  have h1 : 0<a := by linarith
  have h2 : 0<1-2*a := by linarith
  have h3 : 0<1-a := by linarith
  have hs : HasDerivAt (fun x : ℝ => 1-2*x) (-2) a := by simpa using ((hasDerivAt_id a).const_mul 2).const_sub 1
  have hd : HasDerivAt (fun x : ℝ => 1-x) (-1) a := by simpa using (hasDerivAt_id a).const_sub 1
  have h := (((hs.log h2.ne').sub (hasDerivAt_log h1.ne')).div hd h3.ne')
  convert! h using 1
  unfold zeroDeriv
  simp only [Pi.sub_apply]
  ring

private theorem zeroOuter_bounds {a : ℝ} (ha : 5/16≤a) (ha' : a≤1/3) :
    0 ≤ zeroOuter a ∧ zeroOuter a ≤ 2 ∧ zeroDeriv a ≤ 0 := by
  have h1 : 0<a := by linarith
  have h2 : 0<1-2*a := by linarith
  have h3 : 0<1-a := by linarith
  have hratio : (1-2*a)/a ≤ 2 := (div_le_iff₀ h1).mpr (by linarith)
  have hlo := log_le_log h1 (show a≤1-2*a by linarith)
  have hup : log (1-2*a)-log a ≤ 1 := by
    rw [← log_div h2.ne' h1.ne']
    linarith only [log_le_sub_one_of_pos (div_pos h2 h1),hratio]
  have hdiv : 2 ≤ (1-a)/a := (le_div_iff₀ h1).mpr (by linarith)
  have hn : 0≤ 2/(1-2*a)*(1-a) := by positivity
  have hneg : ((-2)/(1-2*a)-1/a)*(1-a)+(log (1-2*a)-log a) ≤ 0 := by
    rw [show ((-2)/(1-2*a)-1/a)*(1-a) = -(2/(1-2*a)*(1-a))-(1-a)/a by ring]
    linarith only [hdiv,hup,hn]
  unfold zeroOuter zeroDeriv
  exact ⟨div_nonneg (sub_nonneg.mpr hlo) h3.le,(div_le_iff₀ h3).mpr (by linarith),
    div_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)⟩

private theorem zeroOuter_eq_inner {a : ℝ} (ha : 5/16≤a) (ha' : a≤1/3) :
    zeroOuter a = tripleInnerProfile a a := by
  unfold zeroOuter tripleInnerProfile
  rw [show 1-a-a = 1-2*a by ring, log_div (by linarith : 1-2*a ≠ 0) (by linarith : a ≠ 0)]

/-- Outer Abel summation for the zero-mark region, with the diagonal lower
sorting boundary. The continuous coefficient is in the original coordinates. -/
theorem zero_outer_prime_upper (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ x : ℝ in atTop, (∑ p ∈ Finset.Ioc ⌊x^(5/16:ℝ)⌋₊ ⌊x^(1/3:ℝ)⌋₊ with p.Prime,
      tripleInnerProfile (normalizedLog x p) (normalizedLog x p)*(p:ℝ)⁻¹) ≤
      (∫ a : ℝ in (5/16)..(1/3), tripleInnerProfile a a/a) + ε := by
  filter_upwards [eventually_uniform_error_above_rpow (c:=5/16) (by norm_num) (show 0<ε/4 by positivity),
    eventually_gt_atTop (1:ℝ)] with x hE hx
  let l := x^(5/16:ℝ)
  let u := x^(1/3:ℝ)
  let f := zeroOuter ∘ normalizedLog x
  have hlo : 1<l := one_lt_rpow hx (by norm_num)
  have hlu : l≤u := rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  have hxlog := log_pos hx
  have htpos {t : ℝ} (ht : t∈Icc l u) : 0<t := (zero_lt_one.trans hlo).trans_le ht.1
  have bounds {t : ℝ} (ht : t∈Icc l u) : 5/16 ≤ normalizedLog x t ∧ normalizedLog x t ≤ 1/3 := normalizedLog_between hx ht
  have hd (t : ℝ) (ht : t∈Icc l u) : HasDerivAt f
      (zeroDeriv (normalizedLog x t)*(1/(t*log x))) t :=
    (zeroOuter_deriv (bounds ht).1 (bounds ht).2).comp t (hasDerivAt_normalizedLog_pos x t (htpos ht))
  have hc : ContinuousOn (fun t : ℝ => zeroDeriv (normalizedLog x t)*(1/(t*log x))) (Icc l u) := by
    intro t ht
    have ht0 := htpos ht
    have hz := (hasDerivAt_normalizedLog_pos x t ht0).continuousAt
    obtain ⟨ha,ha'⟩ := bounds ht
    have hp₁ : 0<normalizedLog x t := by linarith
    have hp₂ : 0<1-2*normalizedLog x t := by linarith
    have hp₃ : 0<1-normalizedLog x t := by linarith
    unfold zeroDeriv
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hI : IntegrableOn (deriv f) (Icc l u) := (hc.congr fun t ht => (hd t ht).deriv).integrableOn_Icc
  have hFTC : (∫ t in Ioc l u, deriv f t) = f u-f l := by
    rw [← intervalIntegral.integral_of_le hlu]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => (hd t (by simpa [uIcc_of_le hlu] using ht)).differentiableAt.hasDerivAt)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hlu).mpr hI)
  have hg {t : ℝ} (ht : t∈Icc l u) : 0≤f t ∧ f t≤2 ∧ zeroDeriv (normalizedLog x t)≤0 := zeroOuter_bounds (bounds ht).1 (bounds ht).2
  have hE' (t : ℝ) (ht : t∈Icc l u) := hE t ht.1
  have herr := abel_error_le_of_nonpos_deriv hlu (show 0≤ε/4 by positivity) hE'
    (hg (left_mem_Icc.mpr hlu)).1 (hg (right_mem_Icc.mpr hlu)).1
    (fun t ht => by rw [(hd t (Ioc_subset_Icc_self ht)).deriv];
                    exact mul_nonpos_of_nonpos_of_nonneg (hg (Ioc_subset_Icc_self ht)).2.2 (by positivity [htpos (Ioc_subset_Icc_self ht)]))
    (hI.mono_set Ioc_subset_Icc_self) (integrableOn_deriv_mul_primeReciprocalError hlo f hI) hFTC
  have hab := primeReciprocal_abel_decomposition_auto hlo hlu f (fun t ht => (hd t ht).differentiableAt) hI
  have hsum : (∑ p ∈ Finset.Ioc ⌊l⌋₊ ⌊u⌋₊ with p.Prime, tripleInnerProfile (normalizedLog x p) (normalizedLog x p)*(p:ℝ)⁻¹) =
      ∑ p ∈ Finset.Ioc ⌊l⌋₊ ⌊u⌋₊ with p.Prime, f p*(p:ℝ)⁻¹ := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hpl,hpu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hh := bounds (show (p:ℝ) ∈ Icc l u from ⟨((Nat.floor_lt (by positivity)).mp hpl).le,(Nat.le_floor_iff (by positivity)).mp hpu⟩)
    rw [←zeroOuter_eq_inner hh.1 hh.2]; rfl
  have hint : (∫ t in Ioc l u, f t/(t*log t)) = ∫ a : ℝ in (5/16)..(1/3), tripleInnerProfile a a/a := by
    rw [show (∫ t in Ioc l u, f t/(t*log t)) = ∫ a : ℝ in (5/16)..(1/3), zeroOuter a/a from
      integral_normalizedLog_weight x (5/16) (1/3) hx (by norm_num) (by norm_num) zeroOuter]
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le (by norm_num : (5/16:ℝ)≤1/3)] at ha
    exact congrArg (fun z : ℝ => z/a) (zeroOuter_eq_inner ha.1 ha.2)
  change _ ≤ _+ε
  rw [hsum,hab,hint]
  nlinarith only [herr,mul_le_mul_of_nonneg_left (hg (left_mem_Icc.mpr hlu)).2.1 (show 0≤2*(ε/4) by positivity)]

end SGDirectRosser

#print axioms SGDirectRosser.zero_outer_prime_upper

namespace SGTripleDistribution

open Finset Filter Real SophieGermain Chen.LinearSieve SGDirectRosser
open scoped Topology

noncomputable def rawScale {X : ℕ} (v : Window X) : ℝ :=
  2*((v.hi-v.lo:ℕ):ℝ)/log (cap X)

/-- A literal integral level gives exact Rosser parameter two. -/
noncomputable def squareLevel (a : ℝ) (X : ℕ) : ℕ := (powerSieveCutoff a X + 1)^2

def ReducedBV (v : (X : ℕ) → Window X) (Q k : ℕ) (a : ℝ) : Prop :=
  ∃ E : ℕ → ℕ → ℝ, (∀X m, 0≤E X m) ∧
    (∀ᶠ X in atTop, BoundsReduced (raw (v X) k) (E X)) ∧
    Upper (fun X => scale (v X) Q) (fun X => ∑ m ∈ Icc 1 (2*(Q*squareLevel a X)), E X m) 0

private theorem cap_top : Tendsto (fun X : ℕ => (cap X:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun X => by exact_mod_cast (show X≤cap X by unfold cap; omega)) tendsto_natCast_atTop_atTop

private theorem cutoff_lt {a : ℝ} (ha : a<1) : ∀ᶠ X : ℕ in atTop, powerSieveCutoff a X < X := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with X hx
  have hx' : 1<(X:ℝ) := by exact_mod_cast (show 1<X by omega)
  apply (Nat.floor_lt' (by omega : X≠0)).mpr
  simpa only [rpow_one] using rpow_lt_rpow_of_exponent_lt hx' ha

private theorem cleanup_limit {a : ℝ} (ha : a<1) :
    Tendsto (fun X : ℕ => log (cap X) * (harmonic (squareLevel a X):ℝ)^2 /
      (cap X:ℝ)^(19/200:ℝ)) atTop (𝓝 0) := by
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ)<19/200)).comp_tendsto cap_top).tendsto_div_nhds_zero
  change Tendsto (fun X : ℕ => (log (cap X))^(3:ℝ)/(cap X:ℝ)^(19/200:ℝ)) atTop (𝓝 0) at hsmall
  have hm : Tendsto (fun X : ℕ => 9*((log (cap X))^3/(cap X:ℝ)^(19/200:ℝ))) atTop (𝓝 0) := by
    convert hsmall.const_mul 9 using 1 <;> norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (0:ℝ)) tendsto_const_nhds hm
  all_goals filter_upwards [cutoff_lt ha, (tendsto_log_atTop.comp cap_top).eventually (eventually_ge_atTop 1)] with X hx hl
  all_goals change 1≤log (cap X:ℝ) at hl
  · positivity
  · have hbound : squareLevel a X ≤ (cap X)^2 := by
      unfold squareLevel
      have hx' : X≤cap X := by unfold cap; omega
      gcongr
      omega
    have hD : 0 < (squareLevel a X:ℝ) := by unfold squareLevel; positivity
    have hlog : log (squareLevel a X) ≤ 2*log (cap X) := by
      convert log_le_log hD (show (squareLevel a X:ℝ) ≤ (cap X:ℝ)^2 by exact_mod_cast hbound) using 1
      simp [Real.log_pow]
    have hH : (harmonic (squareLevel a X):ℝ) ≤ 3*log (cap X) := by
      linarith only [harmonic_le_one_add_log (squareLevel a X),hlog,hl]
    have hH0 : (0:ℝ) ≤ harmonic (squareLevel a X) := by
      exact_mod_cast (show 0≤harmonic (squareLevel a X) by rw [harmonic]; positivity)
    have hlog0 : 0≤log (cap X:ℝ) := by linarith only [hl]
    calc
      _ ≤ log (cap X)*(3*log (cap X))^2/(cap X:ℝ)^(19/200:ℝ) := by gcongr
      _ = _ := by ring

private theorem level_top {a : ℝ} (ha : 0<a) : Tendsto (fun X : ℕ => (squareLevel a X:ℝ)) atTop atTop := by
  have ht := (tendsto_pow_atTop (α:=ℝ) (by decide : 2≠0)).comp
    (tendsto_atTop_mono (fun X : ℕ => (show (powerSieveCutoff a X:ℝ) ≤ (powerSieveCutoff a X:ℝ)+1 by linarith))
      (tendsto_natCast_atTop_atTop.comp (powerSieveCutoff_tendsto a ha)))
  simpa [squareLevel,Function.comp_def] using ht

private theorem profile_two (a ρ : ℝ) (ha : 0<a) (hρ : 0<ρ) (Q : ℕ) :
    ∀ᶠ X : ℕ in atTop, let z := powerSieveCutoff a X
      let P := directPrimes Q z
      rosserEval P primeDensity (z+1) true (squareLevel a X) ≤
        sieveProduct P primeDensity (z+1)*(exp eulerMascheroniConstant + ρ) := by
  filter_upwards [(level_top ha).eventually (eventually_rosser_upper_polynomial_compact 2 2 ρ (by norm_num) le_rfl hρ),
    (powerSieveCutoff_tendsto a ha).eventually (eventually_ge_atTop 2)] with X hp hcut
  let z := powerSieveCutoff a X
  have hlog : 0<log ((z:ℝ)+1) := log_pos (by exact_mod_cast (show 1<z+1 by omega))
  have heq : sieveParameter (squareLevel a X) ((z:ℝ)+1) = 2 := by
    simp [sieveParameter,squareLevel,z,Real.log_pow,mul_div_cancel_right₀ _ hlog.ne']
  have h := hp z hcut heq.ge heq.le _ (directPrimes_spec Q z).1 (directPrimes_spec Q z).2.1
  rw [heq,upperLinearSieveFunction_initial_calibrated 2 (by norm_num) (by norm_num)] at h
  convert h using 1
  ring

private theorem transfer_point {r N W ℓ K φ V F P H Z err ρ M : ℝ}
    (hK : 0<K) (hφ : 0<φ) (hℓ : 0<ℓ) (hZ : 0<Z) (hr : 0≤r) (hV : 0≤V) (hF : 0≤F)
    (hmass : r ≤ (M+ρ)*(2*W/ℓ)) (hpoly : P ≤ V*F)
    (hBV : err ≤ ρ*(K*W/ℓ^2)) (hsieve : N ≤ r/(2*φ)*P+(err+r*(6/Z*H^2))) :
    N ≤ ((M+ρ)*(V*ℓ/φ*F + 12*(ℓ*H^2/Z))/K+ρ)*(K*W/ℓ^2) := by
  have hrφ : 0≤r/(2*φ) := by positivity
  calc
    _ ≤ r/(2*φ)*(V*F)+(ρ*(K*W/ℓ^2)+r*(6/Z*H^2)) :=
      hsieve.trans (_root_.add_le_add (mul_le_mul_of_nonneg_left hpoly hrφ) (_root_.add_le_add hBV le_rfl))
    _ = r*(V*F/(2*φ)+6/Z*H^2)+ρ*(K*W/ℓ^2) := by ring
    _ ≤ ((M+ρ)*(2*W/ℓ))*(V*F/(2*φ)+6/Z*H^2)+ρ*(K*W/ℓ^2) := by
      gcongr
    _ = _ := by field_simp; ring

private theorem small_slack (h : ℝ → ℝ) (hc : ContinuousAt h 0) {b : ℝ} (hb : h 0 < b) :
    ∃ρ, 0<ρ ∧ h ρ<b := by
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp (hc.tendsto.eventually (eventually_lt_nhds hb))
  refine ⟨d/2,half_pos hd,hd' ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos (half_pos hd)]
  linarith

theorem triple_upper_at (v : (X : ℕ) → Window X) {Q c k : ℕ} (hQ : 0<Q) (he : 2∣Q)
    (hc : c<Q) (had : (2*c+1).Coprime Q) {a M : ℝ} (ha : 0<a) (ha' : a<1/4)
    (hmass : Upper (fun X => rawScale (v X)) (fun X => ((raw (v X) k).card:ℝ)) M)
    (hbv : ReducedBV v Q k a) :
    Upper (fun X => scale (v X) Q) (fun X => (((inputs (v X) Q c k).filter Nat.Prime).card:ℝ)) (M/a) := by
  obtain ⟨E,hE,hebound,hsum⟩ := hbv
  let K := 2*twinConstant/admissibleClasses Q
  let A := exp (-eulerMascheroniConstant)/a
  let F := exp eulerMascheroniConstant
  have hK : 0<K := by
    dsimp [K]
    rw [show 2*twinConstant/(admissibleClasses Q:ℝ) = 2*(Chen.chenConst Q/Q.totient) by
      rw [chenConst_div_totient_eq Q hQ]; ring]
    have hCC := Chen.twinConst_pos.trans_le (Chen.twinConst_le_chenConst Q)
    have hφ : (0:ℝ)<Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
    positivity
  have hφ : (0:ℝ)<Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  let z := powerSieveCutoff a
  let V (X : ℕ) := sieveProduct (directPrimes Q (z X)) primeDensity (z X+1)
  have hV : Tendsto (fun X : ℕ => V X * log (cap X)/Q.totient) atTop (𝓝 (K*A)) := by
    have hh := (direct_product_class_limit Q hQ a ha).mul log_cap_ratio
    simp only [mul_one] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with X hx
    have hlog : log (X:ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1<X by omega))).ne'
    change V X*log X/Q.totient*(log (cap X)/log X) = _
    field_simp
  have hac : a<1 := by linarith
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<19/200)).comp cap_top
  intro ε hε
  let G (r : ℝ) := (M+r)*(K*A*(F+r))/K+r
  have hG : ContinuousAt G 0 := by dsimp [G]; fun_prop
  have hG0 : G 0 = M/a := by
    simp only [G,add_zero,A,F,exp_neg]
    field_simp
  obtain ⟨ρ,hρ,hr⟩ := small_slack G hG (b:=M/a+ε) (by rw [hG0]; linarith)
  have hU := ((((hV.mul_const (F+ρ)).add ((cleanup_limit hac).const_mul 12)).const_mul (M+ρ)).div_const K).add_const ρ
  simp only [mul_zero,add_zero] at hU
  have hh := hU.eventually (eventually_lt_nhds hr)
  filter_upwards [hh,hmass ρ hρ,hsum ρ hρ,hebound,profile_two a ρ ha hρ Q,cutoff_lt hac,
    (level_top ha).eventually (eventually_gt_atTop 1),ht.eventually (eventually_gt_atTop ((2*Q:ℕ):ℝ)),eventually_ge_atTop (2:ℕ)] with X hu hm hb hbound hp hcut hlevel hZ hx
  have hP := directPrimes_spec Q (z X)
  have hcop : (2*Q).Coprime (∏ r ∈ directPrimes Q (z X),r) := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨hP.2.2.2.of_dvd_left he,hP.2.2.2⟩
  have h := switched_rosser_upper (v X) k (z X+1) (squareLevel a X) (squareLevel a X)
    hQ hc had hZ _ hP.1 hP.2.1 hP.2.2.1 ((Nat.succ_le_of_lt hcut).trans (v X).left) hcop hlevel le_rfl (E X) (hE X) hbound
  rw [Nat.totient_two_mul_of_even (even_iff_two_dvd.mpr he),Nat.cast_mul,Nat.cast_ofNat] at h
  have hℓ : 0<log (cap X:ℝ) := log_pos (by exact_mod_cast (show 1<cap X by unfold cap; omega))
  have hF : 0≤F+ρ := (add_pos (exp_pos _) hρ).le
  rw [zero_add] at hb
  exact (transfer_point hK hφ hℓ (rpow_pos_of_pos (by unfold cap; positivity) _) (Nat.cast_nonneg _)
    (primeDensity_sieveProduct_pos _ hP.1 hP.2.1 _).le hF hm hp hb h).trans
    (mul_le_mul_of_nonneg_right hu.le (scale_nonneg (v X) Q))

/-- Fixed levels strictly below the half-power distribution threshold suffice
for the endpoint coefficient four times the unrestricted raw mass. -/
theorem triple_upper_endpoint (v : (X : ℕ) → Window X) {Q c k : ℕ}
    (hQ : 0<Q) (he : 2∣Q) (hc : c<Q) (had : (2*c+1).Coprime Q) {M : ℝ}
    (hmass : Upper (fun X => rawScale (v X)) (fun X => ((raw (v X) k).card:ℝ)) M)
    (hbv : ∀ a : ℝ, 0<a → a<1/4 → ReducedBV v Q k a) :
    Upper (fun X => scale (v X) Q)
      (fun X => (((inputs (v X) Q c k).filter Nat.Prime).card:ℝ)) (4*M) := by
  intro ε hε
  obtain ⟨r,hr,hclose⟩ := small_slack (fun r : ℝ => 4*M*(1+r))
    (by fun_prop) (b:=4*M+ε/2) (by simpa using half_pos hε)
  let a : ℝ := 1/4/(1+r)
  have hden : 0<1+r := by linarith
  have ha : 0<a := by dsimp [a]; positivity
  have ha' : a<1/4 := (div_lt_iff₀ hden).2 (by linarith)
  have heq : M/a=4*M*(1+r) := by dsimp [a]; field_simp
  have hu := triple_upper_at v hQ he hc had ha ha' hmass (hbv a ha ha')
  filter_upwards [hu (ε/2) (half_pos hε)] with X HX
  rw [heq] at HX
  exact HX.trans (mul_le_mul_of_nonneg_right (by linarith only [hclose]) (scale_nonneg (v X) Q))

end SGTripleDistribution

#print axioms SGTripleDistribution.triple_upper_at
#print axioms SGTripleDistribution.triple_upper_endpoint

namespace SGTripleDistribution

open Filter SophieGermain SGDirectRosser

/-- The original weighted lower bound on inverse-logarithmic windows follows
from the two unrestricted triple masses and the reduced-class distribution of
each triple population at every fixed sieve exponent below one quarter. -/
theorem original_window_W_lower_of_reduced_triples
    (v : (X : ℕ) → Window X) (j : ℕ) (hv : InverseLogWindows v j)
    {Q c : ℕ} (hQ : 0<Q) (he : 2∣Q) (hc : c.Coprime Q) (hcl : c<Q)
    (had : (2*c+1).Coprime Q)
    (massOne : Upper (fun X => rawScale (v X)) (fun X => ((raw (v X) 1).card:ℝ)) (oneLoss/2))
    (massZero : Upper (fun X => rawScale (v X)) (fun X => ((raw (v X) 0).card:ℝ)) (zeroLoss/4))
    (bvOne : ∀ a : ℝ, 0<a → a<1/4 → ReducedBV v Q 1 a)
    (bvZero : ∀ a : ℝ, 0<a → a<1/4 → ReducedBV v Q 0 a) :
    Lower (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).W) lowerCoeff := by
  apply original_window_W_lower_of_two_uppers v j hv hQ he hc hcl had
  · have hu := triple_upper_endpoint v hQ he hcl had massOne bvOne
    intro ε hε
    filter_upwards [hu (2*ε) (by positivity)] with X hX
    rw [original_one_count]
    linarith only [hX]
  · have hu := triple_upper_endpoint v hQ he hcl had massZero bvZero
    rw [show 4*(zeroLoss/4)=zeroLoss by ring] at hu
    simpa only [original_zero_count] using hu

end SGTripleDistribution

#print axioms SGTripleDistribution.original_window_W_lower_of_reduced_triples

namespace SGDirectRosser

open Real Filter Set MeasureTheory Chen Chen.LinearSieve
open scoped Topology Interval

private noncomputable def oneOuter (a : ℝ) :=
  (log (1-a-5/16) - log (5/16))/(1-a)

private noncomputable def oneDeriv (a : ℝ) :=
  ((-1)/(1-a-5/16)*(1-a) + (log (1-a-5/16) - log (5/16)))/(1-a)^2

private theorem oneOuter_deriv {a : ℝ} (ha : a ≤ 5/16) :
    HasDerivAt oneOuter (oneDeriv a) a := by
  have hgap : 0 < 1-a-5/16 := by linarith
  have hden : 0 < 1-a := by linarith
  have hd : HasDerivAt (fun x : ℝ => 1-x) (-1) a := by
    simpa using (hasDerivAt_id a).const_sub 1
  have hn := (((hd.sub_const (5/16)).log hgap.ne').sub_const (log (5/16))
    ).div hd hden.ne'
  convert! hn using 1
  unfold oneDeriv
  ring

private theorem oneOuter_bounds {a : ℝ} (ha : 19/200 ≤ a) (ha' : a ≤ 5/16) :
    0 ≤ oneOuter a ∧ oneOuter a ≤ 2 ∧ oneDeriv a ≤ 0 := by
  have hgap : 0 < 1-a-5/16 := by linarith
  have hden : 0 < 1-a := by linarith
  have hlo := log_le_log (by norm_num : (0:ℝ) < 5/16) (show 5/16 ≤ 1-a-5/16 by linarith)
  have hup : log (1-a-5/16)-log (5/16) ≤ 1 := by
    rw [← log_div hgap.ne' (by norm_num : (5/16:ℝ) ≠ 0)]
    have hlog := log_le_sub_one_of_pos (div_pos hgap (by norm_num : (0:ℝ) < 5/16))
    linarith
  have hfrac : 1 ≤ (1-a)/(1-a-5/16) := (le_div_iff₀ hgap).mpr (by linarith)
  have hneg : (-1)/(1-a-5/16)*(1-a) + (log (1-a-5/16)-log (5/16)) ≤ 0 := by
    rw [show (-1)/(1-a-5/16)*(1-a) = -((1-a)/(1-a-5/16)) by ring]
    linarith
  unfold oneOuter oneDeriv
  exact ⟨div_nonneg (sub_nonneg.mpr hlo) hden.le, (div_le_iff₀ hden).mpr (by linarith),
    div_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)⟩

private theorem oneOuter_eq_inner {a : ℝ} (ha : a ≤ 5/16) :
    oneOuter a = tripleInnerProfile a (5/16) := by
  unfold oneOuter tripleInnerProfile
  rw [log_div (by linarith : 1-a-5/16 ≠ 0) (by norm_num : (5/16:ℝ) ≠ 0)]

/-- Upper Abel estimate for the outer prime on the one-mark triple region.
The ordered second prime ranges from exponent 5/16 to (1-a)/2. -/
theorem one_outer_prime_upper (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ x : ℝ in atTop, (∑ p ∈ Finset.Ioc ⌊x^(19/200:ℝ)⌋₊ ⌊x^(5/16:ℝ)⌋₊ with p.Prime,
      tripleInnerProfile (normalizedLog x p) (5/16)*(p:ℝ)⁻¹) ≤
      (∫ a : ℝ in (19/200)..(5/16), tripleInnerProfile a (5/16)/a) + ε := by
  filter_upwards [eventually_uniform_error_above_rpow (c:=19/200) (by norm_num)
      (show 0<ε/4 by positivity), eventually_gt_atTop (1:ℝ)] with x hE hx
  let l := x^(19/200:ℝ)
  let u := x^(5/16:ℝ)
  let f := oneOuter ∘ normalizedLog x
  have hlo : 1<l := one_lt_rpow hx (by norm_num)
  have hlu : l≤u := rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  have hxlog := log_pos hx
  have htpos {t : ℝ} (ht : t∈Icc l u) : 0<t := (zero_lt_one.trans hlo).trans_le ht.1
  have bounds {t : ℝ} (ht : t∈Icc l u) : 19/200 ≤ normalizedLog x t ∧ normalizedLog x t ≤ 5/16 := by
    have hx0 := zero_lt_one.trans hx
    have h1 := log_le_log (rpow_pos_of_pos hx0 (19/200)) ht.1
    have h2 := log_le_log (htpos ht) ht.2
    change log t ≤ log (x^(5/16:ℝ)) at h2
    rw [log_rpow hx0] at h1 h2
    exact ⟨(le_div_iff₀ hxlog).mpr h1, (div_le_iff₀ hxlog).mpr h2⟩
  have hd (t : ℝ) (ht : t∈Icc l u) : HasDerivAt f
      (oneDeriv (normalizedLog x t)*(1/(t*log x))) t :=
    (oneOuter_deriv (bounds ht).2).comp t (hasDerivAt_normalizedLog_pos x t (htpos ht))
  have hc : ContinuousOn (fun t : ℝ => oneDeriv (normalizedLog x t)*(1/(t*log x))) (Icc l u) := by
    intro t ht
    have ht0 := htpos ht
    have hz := (hasDerivAt_normalizedLog_pos x t ht0).continuousAt
    have ha := (bounds ht).2
    have hp₁ : 0<1-normalizedLog x t-5/16 := by linarith
    have hp₂ : 0<1-normalizedLog x t := by linarith
    unfold oneDeriv
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hI : IntegrableOn (deriv f) (Icc l u) :=
    (hc.congr fun t ht => (hd t ht).deriv).integrableOn_Icc
  have hFTC : (∫ t in Ioc l u, deriv f t) = f u-f l := by
    rw [← intervalIntegral.integral_of_le hlu]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => (hd t (by simpa [uIcc_of_le hlu] using ht)).differentiableAt.hasDerivAt)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hlu).mpr hI)
  have hg {t : ℝ} (ht : t∈Icc l u) : 0≤f t ∧ f t≤2 ∧ oneDeriv (normalizedLog x t)≤0 :=
    oneOuter_bounds (bounds ht).1 (bounds ht).2
  have hE' (t : ℝ) (ht : t∈Icc l u) := hE t ht.1
  have herr := abel_error_le_of_nonpos_deriv hlu (show 0≤ε/4 by positivity) hE'
    (hg (left_mem_Icc.mpr hlu)).1 (hg (right_mem_Icc.mpr hlu)).1
    (fun t ht => by rw [(hd t (Ioc_subset_Icc_self ht)).deriv]
                    exact mul_nonpos_of_nonpos_of_nonneg (hg (Ioc_subset_Icc_self ht)).2.2
                      (by positivity [htpos (Ioc_subset_Icc_self ht)]))
    (hI.mono_set Ioc_subset_Icc_self) (integrableOn_deriv_mul_primeReciprocalError hlo f hI) hFTC
  have hab := primeReciprocal_abel_decomposition_auto hlo hlu f (fun t ht => (hd t ht).differentiableAt) hI
  have hsum : (∑ p ∈ Finset.Ioc ⌊l⌋₊ ⌊u⌋₊ with p.Prime,
      tripleInnerProfile (normalizedLog x p) (5/16)*(p:ℝ)⁻¹) =
      ∑ p ∈ Finset.Ioc ⌊l⌋₊ ⌊u⌋₊ with p.Prime, f p*(p:ℝ)⁻¹ := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hpl,hpu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hh := bounds (show (p:ℝ) ∈ Icc l u from
      ⟨((Nat.floor_lt (by positivity)).mp hpl).le, (Nat.le_floor_iff (by positivity)).mp hpu⟩)
    rw [← oneOuter_eq_inner hh.2]
    rfl
  have hint : (∫ t in Ioc l u, f t/(t*log t)) =
      ∫ a : ℝ in (19/200)..(5/16), tripleInnerProfile a (5/16)/a := by
    rw [show (∫ t in Ioc l u, f t/(t*log t)) = ∫ a : ℝ in (19/200)..(5/16), oneOuter a/a from
      integral_normalizedLog_weight x (19/200) (5/16) hx (by norm_num) (by norm_num) oneOuter]
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le (by norm_num : (19/200:ℝ)≤5/16)] at ha
    exact congrArg (fun z : ℝ => z/a) (oneOuter_eq_inner ha.2)
  rw [hsum,hab,hint]
  nlinarith only [herr, mul_le_mul_of_nonneg_left (hg (left_mem_Icc.mpr hlu)).2.1
    (show 0≤2*(ε/4) by positivity)]

end SGDirectRosser

#print axioms SGDirectRosser.one_outer_prime_upper
