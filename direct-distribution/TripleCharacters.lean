import TripleEstimates
import ChenTheorem.Lemma9.BombieriVinogradov.Bilinear
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic
import ChenTheorem.Lemma9.BombieriVinogradov.Imprimitive

namespace SGTriplePrimitive

open Finset Chen.BombieriVinogradov

/-- A factor box consists of selected ordered prime pairs and a separate set
of third factors. Each ordered prime pair has a different product. -/
theorem pair_product_injective (P : Finset (ℕ × ℕ))
    (hp : ∀ t ∈ P, t.1.Prime ∧ t.2.Prime ∧ t.1 < t.2) :
    Set.InjOn (fun t : ℕ × ℕ => t.1*t.2) (P : Set (ℕ × ℕ)) := by
  have factors (t : ℕ × ℕ) (ht : t ∈ P) : (t.1*t.2).primeFactorsList = [t.1,t.2] := by
    obtain ⟨h₁,h₂,hlt⟩ := hp t ht
    have perm := Nat.primeFactorsList_unique (n:=t.1*t.2) (l:=[t.1,t.2])
      (by simp) (by simp [h₁,h₂])
    exact perm.symm.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise (by simp [hlt.le])
  intro p hp q hq h
  have hlist := (factors p hp).symm.trans ((congrArg Nat.primeFactorsList h).trans (factors q hq))
  have hpair : p.1=q.1 ∧ p.2=q.2 := by simpa using hlist
  exact Prod.ext hpair.1 hpair.2

def coefficient (S : Finset ℕ) (n : ℕ) : ℂ := if n ∈ S then 1 else 0

/-- The coefficient squared norm equals the actual support cardinality. -/
theorem coefficient_second_moment {S : Finset ℕ} {M N : ℕ} (h : S ⊆ Ioc M (M+N)) :
    ∑ n ∈ Ioc M (M+N), ‖coefficient S n‖^2 = (S.card:ℝ) := by
  calc
    _ = ∑ n ∈ S, ‖coefficient S n‖^2 :=
      (sum_subset h fun n _ hn => by simp [coefficient, hn]).symm
    _ = _ := by simpa using (sum_congr rfl fun n (hn : n ∈ S) =>
      (show ‖coefficient S n‖^2 = (1:ℝ) by simp [coefficient,hn]))

theorem character_interval_coefficient {S : Finset ℕ} {M N q : ℕ}
    (χ : DirichletCharacter ℂ q) (h : S ⊆ Ioc M (M+N)) :
    characterIntervalSum M N (coefficient S) χ = ∑ n ∈ S, χ n := by
  unfold characterIntervalSum
  calc
    _ = ∑ n ∈ S, coefficient S n * χ n :=
      (sum_subset h fun n _ hn => by simp [coefficient,hn]).symm
    _ = _ := sum_congr rfl fun n hn => by simp [coefficient,hn]

noncomputable def boxSum {q : ℕ} (P : Finset (ℕ × ℕ)) (T : Finset ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ := ∑ p ∈ P, ∑ u ∈ T, χ (p.1*p.2*u : ℕ)

theorem boxSum_eq_product {P : Finset (ℕ × ℕ)} {T : Finset ℕ} {q M N K L : ℕ}
    (hp : ∀ t ∈ P, t.1.Prime ∧ t.2.Prime ∧ t.1 < t.2)
    (hP : P.image (fun t => t.1*t.2) ⊆ Ioc M (M+N)) (hT : T ⊆ Ioc K (K+L))
    (χ : DirichletCharacter ℂ q) :
    boxSum P T χ =
      characterIntervalSum M N (coefficient (P.image (fun t => t.1*t.2))) χ *
      characterIntervalSum K L (coefficient T) χ := by
  rw [character_interval_coefficient χ hP, character_interval_coefficient χ hT,
    sum_image (pair_product_injective P hp)]
  simp only [boxSum, sum_mul, mul_sum, Nat.cast_mul, map_mul]
  exact sum_comm

noncomputable def boxMean (D : ℕ) (P : Finset (ℕ × ℕ)) (T : Finset ℕ) : ℝ :=
  ∑ i ∈ characterIndicesIoc D (2*D), primitiveDyadicWeight i * ‖boxSum P T i.2‖

/-- The primitive first moment over conductors in (D,2D], squared. The
coefficient energies are the numbers of selected prime pairs and third factors. -/
theorem boxMean_sq_card :
    ∃ C : ℝ, 0<C ∧ ∀ (D M N K L : ℕ) (P : Finset (ℕ × ℕ)) (T : Finset ℕ),
      1≤D → (∀ t ∈ P, t.1.Prime ∧ t.2.Prime ∧ t.1 < t.2) →
      P.image (fun t => t.1*t.2) ⊆ Ioc M (M+N) → T ⊆ Ioc K (K+L) →
      (boxMean D P T)^2 ≤
        (C * (2*(D:ℝ) + (N:ℝ)/D) * P.card) * (C * (2*(D:ℝ) + (L:ℝ)/D) * T.card) := by
  obtain ⟨C,hC,hs⟩ := bilinearCharacterMean_dyadic_sq_le
  refine ⟨C,hC,?_⟩
  intro D M N K L P T hD hp hP hT
  have h := hs D (2*D) M N K L (coefficient (P.image fun t => t.1*t.2)) (coefficient T) hD (by omega)
  rw [coefficient_second_moment hP,coefficient_second_moment hT,
    card_image_of_injOn (pair_product_injective P hp)] at h
  unfold boxMean
  simpa only [boxSum_eq_product hp hP hT, norm_mul, ← mul_assoc,Nat.cast_mul,Nat.cast_ofNat] using h

/-- The two mixed length terms and the small- and large-conductor terms of the
rectangular estimate, with the actual support sizes as coefficients. -/
theorem boxMean_sq_expanded :
    ∃ C : ℝ, 0<C ∧ ∀ (D M N K L : ℕ) (P : Finset (ℕ × ℕ)) (T : Finset ℕ),
      1≤D → (∀ t ∈ P, t.1.Prime ∧ t.2.Prime ∧ t.1 < t.2) →
      P.image (fun t => t.1*t.2) ⊆ Ioc M (M+N) → T ⊆ Ioc K (K+L) →
      (boxMean D P T)^2 ≤ C^2 * P.card * T.card *
        (4*(D:ℝ)^2 + 2*N + 2*L + (N:ℝ)*L/(D:ℝ)^2) := by
  obtain ⟨C,hC,h⟩ := boxMean_sq_card
  refine ⟨C,hC,?_⟩
  intro D M N K L P T hD hp hP hT
  apply (h D M N K L P T hD hp hP hT).trans_eq
  have hd : (D:ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  field_simp
  ring

/-- A finite saving by a factor H for a single rectangle. The length and
conductor inequalities bound each of the four large-sieve terms. -/
theorem boxMean_le_of_geometry :
    ∃ C : ℝ, 0<C ∧ ∀ (D M N K L : ℕ) (P : Finset (ℕ × ℕ)) (T : Finset ℕ) (X H : ℝ),
      1≤D → (∀ t ∈ P, t.1.Prime ∧ t.2.Prime ∧ t.1 < t.2) →
      P.image (fun t => t.1*t.2) ⊆ Ioc M (M+N) → T ⊆ Ioc K (K+L) →
      0<H → H≤D → 4*((D:ℝ)*H)^2≤X → 2*N*H^2≤X → 2*L*H^2≤X → (N:ℝ)*L≤X →
      boxMean D P T ≤ 2*C*X/H := by
  obtain ⟨C,hC,h⟩ := boxMean_sq_expanded
  refine ⟨C,hC,?_⟩
  intro D M N K L P T X H hD hp hP hT hH hHD hd hn hl hnl
  have hpc : P.card ≤ N := by
    calc
      P.card = (P.image fun t => t.1*t.2).card := (card_image_of_injOn (pair_product_injective P hp)).symm
      _ ≤ (Ioc M (M+N)).card := card_le_card hP
      _ = N := by simp
  have htc : T.card ≤ L := (card_le_card hT).trans_eq (by simp)
  have hcards : (P.card:ℝ)*T.card ≤ X :=
    (mul_le_mul (by exact_mod_cast hpc) (by exact_mod_cast htc) (by positivity) (by positivity)).trans hnl
  have hx : 0≤X := (by positivity : 0≤(N:ℝ)*L).trans hnl
  have hH2 := sq_pos_of_pos hH
  have hd' : 4*(D:ℝ)^2 ≤ X/H^2 := (le_div_iff₀ hH2).2 (by linarith only [hd])
  have hn' : 2*(N:ℝ) ≤ X/H^2 := (le_div_iff₀ hH2).2 hn
  have hl' : 2*(L:ℝ) ≤ X/H^2 := (le_div_iff₀ hH2).2 hl
  have hlast : (N:ℝ)*L/(D:ℝ)^2 ≤ X/H^2 := calc
    _ ≤ X/(D:ℝ)^2 := div_le_div_of_nonneg_right hnl (sq_nonneg _)
    _ ≤ X/H^2 := div_le_div_of_nonneg_left hx hH2 (by gcongr)
  have hfactor : 4*(D:ℝ)^2 + 2*N + 2*L + (N:ℝ)*L/(D:ℝ)^2 ≤ 4*(X/H^2) := by
    linarith only [hd',hn',hl',hlast]
  have hs : (boxMean D P T)^2 ≤ (2*C*X/H)^2 := calc
    _ ≤ _ := h D M N K L P T hD hp hP hT
    _ = C^2 * ((P.card:ℝ)*T.card) *
        (4*(D:ℝ)^2 + 2*N + 2*L + (N:ℝ)*L/(D:ℝ)^2) := by ring
    _ ≤ C^2 * X * (4*(X/H^2)) := by gcongr
    _ = _ := by ring
  apply (sq_le_sq₀ _ (by positivity : 0≤2*C*X/H)).mp hs
  unfold boxMean
  exact sum_nonneg fun i _ => mul_nonneg (primitiveDyadicWeight_nonneg i) (norm_nonneg _)

end SGTriplePrimitive

#print axioms SGTriplePrimitive.pair_product_injective
#print axioms SGTriplePrimitive.coefficient_second_moment
#print axioms SGTriplePrimitive.boxSum_eq_product
#print axioms SGTriplePrimitive.boxMean_sq_card
#print axioms SGTriplePrimitive.boxMean_sq_expanded
#print axioms SGTriplePrimitive.boxMean_le_of_geometry

namespace SGTripleImprimitive

open Finset Chen.BombieriVinogradov SGTripleDistribution SGTriplePrimitive SophieGermain

theorem changeLevel_apply {d q : ℕ} (hd : d ∣ q) (χ : DirichletCharacter ℂ d) (n : ℕ) :
    DirichletCharacter.changeLevel hd χ n = if n.Coprime q then χ n else 0 := by
  by_cases h : n.Coprime q
  · rw [if_pos h]
    simpa only [Int.cast_natCast] using
      DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hd (Nat.isCoprime_iff_coprime.mpr h)
  · rw [if_neg h]
    exact MulChar.map_nonunit _ (fun hh => h ((ZMod.isUnit_iff_coprime _ _).mp hh))

/-- Changing from d to d*m requires only the extra unit restriction modulo m.
The original character already enforces the unit restriction modulo d. -/
theorem changeLevel_product {d : ℕ} (m : ℕ) (χ : DirichletCharacter ℂ d) (n : ℕ) :
    DirichletCharacter.changeLevel (dvd_mul_right d m) χ n = if n.Coprime m then χ n else 0 := by
  rw [changeLevel_apply]
  by_cases hm : n.Coprime m
  · rw [if_pos hm]
    by_cases hd : n.Coprime d
    · rw [if_pos (Nat.coprime_mul_iff_right.mpr ⟨hd,hm⟩)]
    · rw [if_neg (fun hh => hd (Nat.coprime_mul_iff_right.mp hh).1)]
      exact (MulChar.map_nonunit χ (fun hh => hd ((ZMod.isUnit_iff_coprime _ _).mp hh))).symm
  · rw [if_neg hm, if_neg (fun hh => hm (Nat.coprime_mul_iff_right.mp hh).2)]

/-- For a single inducing source, the error is bounded by the actual number of nonunits. -/
theorem single_lift_error {d q : ℕ} (hd : d ∣ q) (χ : DirichletCharacter ℂ d) (S : Finset ℕ) :
    ‖(∑ n ∈ S, DirichletCharacter.changeLevel hd χ n) - ∑ n ∈ S, χ n‖ ≤
      ((S.filter fun n => ¬n.Coprime q).card:ℝ) := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ S, if ¬n.Coprime q then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro n _
      rw [changeLevel_apply]
      by_cases h : n.Coprime q
      · rw [if_pos h, sub_self, norm_zero, if_neg (not_not_intro h)]
      · rw [if_neg h,zero_sub,norm_neg,if_pos h]
        exact DirichletCharacter.norm_le_one χ (n:ZMod d)
    _ = _ := by rw [← sum_filter]; simp

abbrev Source (q : ℕ) := Σ d : ↥q.divisors, {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}

noncomputable def liftError (S : Finset ℕ) {q : ℕ} (s : Source q) : ℝ :=
  ‖(∑ n ∈ S, DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors s.1.2) s.2.1 n) -
    ∑ n ∈ S, s.2.1 n‖

/-- The elementary support bound counts the chosen inducing sources explicitly. -/
theorem raw_lift_error_families {X : ℕ} (v : Window X) (k D B : ℕ)
    (F : (q : ℕ) → Finset (Source q)) (hF : ∀ q ∈ Icc 1 D, (F q).card ≤ B) :
    (∑ q ∈ Icc 1 D, (∑ s ∈ F q, liftError (raw v k) s)/(q.totient:ℝ)) ≤
      B * (((raw v k).card:ℝ) * (6/(cap X:ℝ)^(19/200:ℝ) * (harmonic D:ℝ)^2)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (nonunit_sum v k D) (Nat.cast_nonneg B))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _s ∈ F q, (((raw v k).filter fun n => ¬n.Coprime q).card:ℝ) :=
      sum_le_sum fun s _ => single_lift_error (Nat.dvd_of_mem_divisors s.1.2) s.2.1 _
    _ = ((F q).card:ℝ) * _ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hF q hq) (by positivity)

/-- There are at most K squared primitive inducing sources of conductor at
most K for each ambient modulus, including composite moduli. -/
theorem small_source_card {q K : ℕ} (F : Finset (Source q)) (hF : ∀ s ∈ F, s.1.1 ≤ K) :
    F.card ≤ K^2 := by
  classical
  let forget (s : Source q) : Σ d : ℕ, DirichletCharacter ℂ d := ⟨s.1.1,s.2.1⟩
  have hc : F.card ≤ (characterIndices K).card := by
    apply card_le_card_of_injOn forget
    · intro s hs
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors s.1.2,hF s hs⟩,mem_univ _⟩
    · rintro ⟨⟨d,hd⟩,⟨χ,hχ⟩⟩ _ ⟨⟨e,he⟩,⟨ψ,hψ⟩⟩ _ hh
      change (⟨d,χ⟩ : Σ k : ℕ, DirichletCharacter ℂ k) = ⟨e,ψ⟩ at hh
      cases hh
      rfl
  apply hc.trans
  rw [characterIndices,card_sigma]
  calc
    _ ≤ ∑ _d ∈ Icc 1 K, K := by
      apply sum_le_sum
      intro d hd
      letI : NeZero d := ⟨(show 0 < d from (mem_Icc.mp hd).1).ne'⟩
      rw [card_univ, ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d]
      exact d.totient_le.trans (mem_Icc.mp hd).2
    _ = _ := by simp [sq]

/-- An explicit small-conductor lifting error for the full rough triple
population, with its conductor multiplicity accounted for. -/
theorem raw_small_lift_error {X : ℕ} (v : Window X) (k D K : ℕ)
    (F : (q : ℕ) → Finset (Source q)) (hF : ∀ q ∈ Icc 1 D, ∀ s ∈ F q, s.1.1 ≤ K) :
    (∑ q ∈ Icc 1 D, (∑ s ∈ F q, liftError (raw v k) s)/(q.totient:ℝ)) ≤
      (K^2:ℕ) * (((raw v k).card:ℝ) * (6/(cap X:ℝ)^(19/200:ℝ) * (harmonic D:ℝ)^2)) :=
  raw_lift_error_families v k D (K^2) F fun q hq => small_source_card (F q) (hF q hq)

def unitPairs (m : ℕ) (P : Finset (ℕ × ℕ)) := P.filter fun p => (p.1*p.2).Coprime m
def unitThird (m : ℕ) (T : Finset ℕ) := T.filter fun u => u.Coprime m

/-- On a rectangular factor box the lift is exact after filtering each of the
two supports. Both filtered supports are independent of the inducing character. -/
theorem box_lift_eq {d : ℕ} (m : ℕ) (P : Finset (ℕ × ℕ)) (T : Finset ℕ)
    (χ : DirichletCharacter ℂ d) :
    boxSum P T (DirichletCharacter.changeLevel (dvd_mul_right d m) χ) =
      boxSum (unitPairs m P) (unitThird m T) χ := by
  unfold boxSum unitPairs unitThird
  simp only [sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : (p.1*p.2).Coprime m
  · rw [if_pos hp]
    apply sum_congr rfl
    intro u _
    rw [changeLevel_product]
    by_cases hu : u.Coprime m
    · rw [if_pos (Nat.coprime_mul_iff_left.mpr ⟨hp,hu⟩),if_pos hu]
    · rw [if_neg (fun hh => hu (Nat.coprime_mul_iff_left.mp hh).2),if_neg hu]
  · rw [if_neg hp]
    apply sum_eq_zero
    intro u _
    rw [changeLevel_product,if_neg (fun h => hp (Nat.coprime_mul_iff_left.mp h).1)]

noncomputable def liftedBoxMean (D m : ℕ) (P : Finset (ℕ × ℕ)) (T : Finset ℕ) : ℝ := by
  classical
  exact ∑ i ∈ characterIndicesIoc D (2*D), if i.2.IsPrimitive then
    ((i.1*m).totient:ℝ)⁻¹ * ‖boxSum P T (DirichletCharacter.changeLevel (dvd_mul_right i.1 m) i.2)‖ else 0

theorem liftedBoxMean_le (D m : ℕ) (hm : 0<m) (P : Finset (ℕ × ℕ)) (T : Finset ℕ) :
    liftedBoxMean D m P T ≤ (m.totient:ℝ)⁻¹ * boxMean D (unitPairs m P) (unitThird m T) := by
  classical
  unfold liftedBoxMean boxMean
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hd : 0 < i.1 := lt_of_le_of_lt (Nat.zero_le D) (mem_Ioc.mp (mem_sigma.mp hi).1).1
  by_cases h : i.2.IsPrimitive
  · simp only [h,if_true,primitiveDyadicWeight,mul_one,box_lift_eq,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hφd : (0:ℝ) < i.1.totient := by exact_mod_cast Nat.totient_pos.mpr hd
    have hφm : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
    have hφp : (0:ℝ) < (i.1*m).totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hd hm)
    rw [mul_comm ((m.totient:ℝ)⁻¹) _,← mul_inv]
    apply (inv_le_inv₀ hφp (mul_pos hφd hφm)).2
    exact_mod_cast Nat.totient_super_multiplicative i.1 m
  · simp [h,primitiveDyadicWeight]

/-- Summing the ambient multiples of each medium or large primitive conductor
costs at most a harmonic square, uniformly for the filtered rectangular boxes. -/
theorem lifted_boxes_le_of_geometry :
    ∃ C : ℝ, 0<C ∧ ∀ (R D M N K L : ℕ) (P : Finset (ℕ × ℕ)) (T : Finset ℕ) (X H : ℝ),
      1≤D → (∀ t ∈ P, t.1.Prime ∧ t.2.Prime ∧ t.1 < t.2) →
      P.image (fun t => t.1*t.2) ⊆ Ioc M (M+N) → T ⊆ Ioc K (K+L) →
      0<H → H≤D → 4*((D:ℝ)*H)^2≤X → 2*N*H^2≤X → 2*L*H^2≤X → (N:ℝ)*L≤X →
      (∑ m ∈ Icc 1 R, liftedBoxMean D m P T) ≤ (harmonic R:ℝ)^2 * (2*C*X/H) := by
  obtain ⟨C,hC,h⟩ := boxMean_le_of_geometry
  refine ⟨C,hC,?_⟩
  intro R D M N K L P T X H hD hp hP hT hH hHD hd hn hl hnl
  have hx : 0≤X := (by positivity : 0≤(N:ℝ)*L).trans hnl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (reciprocalTotientSum_le_harmonic_sq R)
    (by positivity : 0≤2*C*X/H))
  unfold reciprocalTotientSum
  rw [sum_mul]
  apply sum_le_sum
  intro m hm
  refine (liftedBoxMean_le D m (mem_Icc.mp hm).1 P T).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply h D M N K L _ _ X H hD (fun t ht => hp t (filter_subset _ _ ht)) _ _ hH hHD hd hn hl hnl
  · exact (image_subset_image (filter_subset _ _)).trans hP
  · exact (filter_subset _ _).trans hT

end SGTripleImprimitive

#print axioms SGTripleImprimitive.raw_lift_error_families
#print axioms SGTripleImprimitive.raw_small_lift_error
#print axioms SGTripleImprimitive.box_lift_eq
#print axioms SGTripleImprimitive.lifted_boxes_le_of_geometry
