import TripleProgressions
import TripleBVCore
import TripleMass

namespace SGTripleBVParameters

open Filter Real

def splitExponent (A : ℕ) := 2*A+12
noncomputable def boxRefinement (A x : ℕ) : ℕ := ⌈(log x)^(A+4)⌉₊
noncomputable def saving (A x : ℕ) : ℝ := (log x)^(splitExponent A)
noncomputable def conductorCut (A x : ℕ) : ℕ := ⌈saving A x⌉₊
noncomputable def ambientLevel (β : ℝ) (x : ℕ) : ℕ := ⌊(x:ℝ)^β⌋₊
noncomputable def blockCount (β : ℝ) (x : ℕ) : ℕ := (ambientLevel β x).log2+1

private theorem log2_size {n x : ℕ} (hn : 1≤n) (hnx : n≤x) (hL : 1≤log (x:ℝ)) :
    ((n.log2+1:ℕ):ℝ) ≤ 4*log (x:ℝ) := by
  have hpow : (2:ℝ)^n.log2 ≤ x := by exact_mod_cast (Nat.log2_self_le (by omega : n≠0)).trans hnx
  have h := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) _) hpow
  rw [Real.log_pow] at h
  have ht : (1/2:ℝ)≤log 2 := by linarith [Real.log_two_gt_d9]
  have hhalf := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n.log2 (α:=ℝ))
  push_cast
  linarith

/-- Positive rounded parameters, coverage of every modulus through floor(x^β),
and the rough-factor and dyadic-conductor conditions of the large sieve. -/
theorem eventual_geometry (A : ℕ) {β : ℝ} (hβ : 0<β) (hb : β<1/2) :
    ∀ᶠ x : ℕ in atTop,
      let K := boxRefinement A x
      let F := conductorCut A x
      let H := saving A x
      let D := ambientLevel β x
      let J := blockCount β x
      2≤log (x:ℝ) ∧ 0<K ∧ 1≤F ∧ (F:ℝ)≤(log x)^(splitExponent A+1) ∧
      1≤D ∧ D≤x ∧ (D:ℝ)≤sqrt x ∧ D≤F*2^J ∧ 0<H ∧ H≤F ∧
      2*H^2≤(x:ℝ)^(19/200:ℝ) ∧ ∀ j<J, 4*(((F*2^j:ℕ):ℝ)*H)^2≤2*x := by
  let P := splitExponent A
  have ht := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2:ℝ))
  filter_upwards [ht,eventually_ge_atTop (2:ℕ),
    Chen.eventually_const_mul_log_pow_le_rpow 2 (P*2) (by norm_num : (0:ℝ)<19/200),
    Chen.eventually_const_mul_log_pow_le_rpow 4 (P*2) (sub_pos.mpr hb)] with x hL hx hrough hbig
  let L := log (x:ℝ)
  have hx1 : (1:ℝ)≤x := by exact_mod_cast (show 1≤x by omega)
  have hxpos : (0:ℝ)<x := by positivity
  have hL₁ : 1≤L := by dsimp [L]; change 2≤log (x:ℝ) at hL; linarith
  have hH₁ : 1≤saving A x := one_le_pow₀ hL₁
  have hH : 0<saving A x := zero_lt_one.trans_le hH₁
  have hHF : saving A x ≤ conductorCut A x := Nat.le_ceil _
  have hF₁ : 1≤conductorCut A x := by exact_mod_cast hH₁.trans hHF
  have hF₂ : (conductorCut A x:ℝ) ≤ 2*saving A x :=
    (Nat.ceil_lt_add_one hH.le).le.trans (by linarith)
  have hFlog : (conductorCut A x:ℝ)≤L^(P+1) := by
    rw [pow_succ,mul_comm (L^P)]
    exact hF₂.trans (mul_le_mul_of_nonneg_right hL hH.le)
  have hK : 0<boxRefinement A x := Nat.ceil_pos.mpr (pow_pos (zero_lt_one.trans_le hL₁) _)
  have h₀ : (ambientLevel β x:ℝ)≤(x:ℝ)^β := Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) _)
  have h₁ : 1≤ambientLevel β x := (Nat.one_le_floor_iff _).mpr (one_le_rpow hx1 hβ.le)
  have h₂ : (ambientLevel β x:ℝ)≤sqrt x := by
    rw [sqrt_eq_rpow]
    exact h₀.trans (rpow_le_rpow_of_exponent_le hx1 hb.le)
  have h₃ : ambientLevel β x≤x := by
    have hxx : (x:ℝ)^β ≤ (x:ℝ) := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx1 (show β≤1 by linarith)
    exact_mod_cast h₀.trans hxx
  have hcov : ambientLevel β x ≤ conductorCut A x*2^(blockCount β x) :=
    (Nat.lt_log2_self (n:=ambientLevel β x)).le.trans (Nat.le_mul_of_pos_left _ hF₁)
  change 2≤L ∧ _ 
  refine ⟨hL,hK,hF₁,hFlog,h₁,h₃,h₂,hcov,hH,hHF,?_,?_⟩
  · simpa only [saving,← pow_mul] using hrough
  · intro j hj
    have hju : j≤(ambientLevel β x).log2 := Nat.le_of_lt_succ hj
    have hjD : (2:ℝ)^j ≤ ambientLevel β x := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) hju).trans (Nat.log2_self_le (by omega : ambientLevel β x≠0))
    have hfit : 2*(((conductorCut A x*2^j:ℕ):ℝ)*saving A x) ≤ sqrt x := by
      calc
        _ ≤ 2*((2*saving A x)*(x:ℝ)^β*saving A x) := by
          push_cast
          gcongr
          exact hjD.trans h₀
        _ = (4*L^(P*2))*(x:ℝ)^β := by change _ = (4*(log (x:ℝ))^(P*2))*_; rw [pow_mul]; dsimp only [saving,P]; ring
        _ ≤ (x:ℝ)^(1/2-β)*(x:ℝ)^β := mul_le_mul_of_nonneg_right hbig (rpow_nonneg (Nat.cast_nonneg _) _)
        _ = sqrt x := by rw [← rpow_add hxpos,sub_add_cancel,sqrt_eq_rpow]
    have hsq := pow_le_pow_left₀ (by positivity) hfit 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    nlinarith only [hsq,Nat.cast_nonneg (α:=ℝ) x]

/-- Counts of conductor blocks and boxes, and the size of all endpoint-strip
terms, at the very same integer parameter choices. -/
theorem eventual_costs (A : ℕ) {β : ℝ} (hβ : 0<β) (hb : β<1/2) :
    ∀ᶠ x : ℕ in atTop,
      let L := log (x:ℝ)
      let K := boxRefinement A x
      let D := ambientLevel β x
      let J := blockCount β x
      (J:ℝ)≤4*L ∧ (harmonic D:ℝ)≤2*L ∧ (D:ℝ)≤x/L^(A+4) ∧ 1≤(x:ℝ)/L^(A+4) ∧
      ∀ B : ℕ, 1≤B → B≤x →
        (((B.log2+1)*K:ℕ):ℝ)≤8*L^(A+5) ∧ ((B/K:ℕ):ℝ)≤x/L^(A+4) := by
  filter_upwards [eventual_geometry A hβ hb,
    Chen.eventually_const_mul_log_pow_le_rpow 1 (A+4) (show 0<1-β by linarith)] with x h hlog
  obtain ⟨hL,hK,_,_,hD,hDx,_⟩ := h
  let L := log (x:ℝ)
  let D := ambientLevel β x
  let K := boxRefinement A x
  have hL₁ : 1≤L := by dsimp [L]; linarith
  have hLpos : 0<L := zero_lt_one.trans_le hL₁
  have hxpos : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have hJ := log2_size hD hDx hL₁
  have hH : (harmonic D:ℝ)≤2*L := by
    have hln : log (D:ℝ)≤L := log_le_log (by exact_mod_cast (show 0<D from hD)) (by exact_mod_cast hDx)
    linarith [harmonic_le_one_add_log D]
  have hfloor : (D:ℝ)≤(x:ℝ)^β := Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) _)
  have hpow : L^(A+4)≤(x:ℝ)^(1-β) := by simpa only [one_mul] using hlog
  have hbudget : (D:ℝ)≤ (x:ℝ)/L^(A+4) := (le_div_iff₀ (pow_pos hLpos _)).2 (calc
    _ ≤ (x:ℝ)^β*(x:ℝ)^(1-β) := mul_le_mul hfloor hpow (pow_nonneg hLpos.le _) (rpow_nonneg (Nat.cast_nonneg _) _)
    _ = x := by rw [←rpow_add hxpos,add_sub_cancel,rpow_one])
  refine ⟨hJ,hH,hbudget,(by exact_mod_cast hD : (1:ℝ)≤D).trans hbudget,?_⟩
  intro B hB hBx
  have hlow : L^(A+4) ≤ K := Nat.le_ceil _
  have hhigh : (K:ℝ)≤2*L^(A+4) := (Nat.ceil_lt_add_one (pow_pos hLpos (A+4)).le).le.trans
    (by linarith [one_le_pow₀ hL₁ (n:=A+4)])
  refine ⟨?_,(le_div_iff₀ (pow_pos hLpos _)).2 ?_⟩
  · calc
      (((B.log2+1)*K:ℕ):ℝ) ≤ (4*L)*(2*L^(A+4)) := by
        rw [Nat.cast_mul]
        exact mul_le_mul (log2_size hB hBx hL₁) hhigh (Nat.cast_nonneg _) (by positivity)
      _ = 8*L^(A+5) := by rw [show A+5=(A+4)+1 by omega,pow_succ]; ring
  · calc
      _ ≤ ((B/K:ℕ):ℝ)*K := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg _)
      _ ≤ B := by exact_mod_cast Nat.div_mul_le_self B K
      _ ≤ x := by exact_mod_cast hBx

end SGTripleBVParameters

#print axioms SGTripleBVParameters.eventual_geometry
#print axioms SGTripleBVParameters.eventual_costs

namespace SGTripleDistribution

open Finset Filter Real SophieGermain SGTripleRectClasses SGTripleImprimitive SGSmallBoxes
open scoped Classical

private noncomputable def lowBoxSources (F q : ℕ) : Finset (Source q) :=
  univ.filter fun s : Source q => s.1.1≤F ∧ s.2.1≠1

private theorem lowBoxSources_range {F q : ℕ} {s : Source q} (hs : s ∈ lowBoxSources F q) :
    2≤s.1.1 ∧ s.1.1≤F := by
  obtain ⟨hd,hχ⟩ := (mem_filter.mp hs).2
  have hpos := Nat.pos_of_mem_divisors s.1.2
  have hne : s.1.1 ≠ 1 := by
    intro hone
    have allone (d : ℕ) (he : d=1) (χ : DirichletCharacter ℂ d) : χ=1 := by
      subst d
      exact Subsingleton.elim _ _
    exact hχ (allone _ hone _)
  exact ⟨by omega,hd⟩

/-- The actual low primitive-source mean for one grouped window box uses the
same lifted characters, pair support and prime interval as the box estimate. -/
theorem actual_box_low_sum {X A B K L Y : ℕ} (one : Bool) (i : ℕ×ℕ) (D F : ℕ)
    (hT : boxSingletonSet X A B K one i = (Ioc L Y).filter Nat.Prime) :
    (∑ q ∈ Icc 1 D, sourceMean (groupedWindowBox X A B K one i) coordinateProduct q (·≤F)) =
      sourceBoxTotal D L Y (boxHighPrimePairs X B K i) (lowBoxSources F) := by
  unfold sourceBoxTotal
  apply sum_congr rfl
  intro q _
  rw [sum_div]
  unfold lowBoxSources
  rw [sum_filter]
  unfold sourceMean
  apply sum_congr rfl
  intro s _
  by_cases hs : s.1.1≤F ∧ s.2.1≠1
  · rw [if_pos hs,if_pos hs]
    rw [← hT]
    have he := groupedWindowBox_character (X:=X) (A:=A) (B:=B) (K:=K) one i (lifted s)
    exact congrArg (fun z : ℂ => ‖z‖/(q.totient:ℝ)) he
  · rw [if_neg hs,if_neg hs]

/-- Every window rectangle, including an empty one, obeys the uniform
conductor estimate. The scale is the original cap, independently of the
window and the grid index. -/
theorem window_box_budget (k r : ℕ) :
    ∃ C₁ C₂ : ℝ, 0<C₁ ∧ 0<C₂ ∧ ∀ᶠ X : ℕ in atTop, ∀ (D F J K : ℕ)
      (v : Window X) (one : Bool) (i : ℕ×ℕ) (a : ℕ → ℕ) (H : ℝ),
      0<K → 1≤F → (F:ℝ)≤log (cap X)^r → D≤cap X → D≤F*2^J →
      (∀ q ∈ Icc 1 D, (a q).Coprime q) → 0<H → H≤F →
      2*H^2≤(cap X:ℝ)^(19/200:ℝ) →
      (∀ j<J, 4*(((F*2^j:ℕ):ℝ)*H)^2≤2*(cap X)) →
      (∑ q ∈ Icc 1 D, classError (groupedWindowBox X (2*v.lo+1) (2*v.hi+1) K one i)
        coordinateProduct q (a q)) ≤
        C₁*(cap X)/log (cap X)^k + J*((harmonic D:ℝ)^2*(4*C₂*(cap X)/H)) := by
  obtain ⟨C₁,h₁,hsmall⟩ := summed_lifted_box_saving k r
    (show (0:ℝ)<19/200 by norm_num) (show (0:ℝ)<2 by norm_num)
  obtain ⟨C₂,h₂,hbig⟩ := SGTripleRectGeometry.window_box_geometry
  have hcap : Tendsto cap atTop atTop :=
    tendsto_atTop_mono (fun X => (by unfold cap; omega : X ≤ cap X)) tendsto_id
  refine ⟨C₁,C₂,h₁,h₂,?_⟩
  filter_upwards [hcap.eventually hsmall,eventually_ge_atTop (1:ℕ)] with X hs hx
  intro D F J K v one i a H hK hF hFl hD hDJ ha hH hHF hrough hblocks
  have hlarge := hbig X D F J K v one i a H hK hF hDJ ha hH hHF hrough hblocks
  let A := 2*v.lo+1
  let B := 2*v.hi+1
  let V := boxSingletonSet X A B K one i
  let U := boxCofactorSet X B K i
  have hL : 0<log (cap X:ℝ) := log_pos (by exact_mod_cast (show 1<cap X by unfold cap; omega))
  have hnon : 0≤C₁*(cap X)/log (cap X)^k := by positivity
  have hlow : (∑ q ∈ Icc 1 D, sourceMean (groupedWindowBox X A B K one i)
      coordinateProduct q (·≤F)) ≤ C₁*(cap X)/log (cap X)^k := by
    by_cases hV : V.Nonempty
    · by_cases hU : U.Nonempty
      · have hAB : A≤B := by dsimp [A,B]; have := v.ordered; omega
        obtain ⟨lo,Y,he,hlo,hY,_,hPY⟩ := SGTripleRectGeometry.singleton_interval_pair_mass one i hAB hK hV hU
        rw [actual_box_low_sum one i D F he]
        refine hs D F lo Y (boxHighPrimePairs X B K i) (lowBoxSources F) hD hFl hY hlo ?_
          (fun _ _ _ hh => lowBoxSources_range hh)
        have hB : B≤cap X := by dsimp [B]; unfold cap; have := v.right; omega
        exact_mod_cast hPY.trans (Nat.mul_le_mul_left 2 hB)
      · change (∑ q ∈ Icc 1 D, sourceMean (V ×ˢ U) coordinateProduct q (·≤F)) ≤ _
        rw [not_nonempty_iff_eq_empty.mp hU]
        simpa [sourceMean,rowTwist] using hnon
    · change (∑ q ∈ Icc 1 D, sourceMean (V ×ˢ U) coordinateProduct q (·≤F)) ≤ _
      rw [not_nonempty_iff_eq_empty.mp hV]
      simpa [sourceMean,rowTwist] using hnon
  apply hlarge.trans
  convert add_le_add hlow (le_refl (J*((harmonic D:ℝ)^2*(4*C₂*(cap X)/H)))) using 1
  ring

/-- The total cost over the actual finite grid, using its exact cardinality. -/
theorem window_boxes_budget (k r : ℕ) :
    ∃ C₁ C₂ : ℝ, 0<C₁ ∧ 0<C₂ ∧ ∀ᶠ X : ℕ in atTop, ∀ (D F J K : ℕ)
      (v : Window X) (one : Bool) (a : ℕ → ℕ) (H : ℝ),
      0<K → 1≤F → (F:ℝ)≤log (cap X)^r → D≤cap X → D≤F*2^J →
      (∀ q ∈ Icc 1 D, (a q).Coprime q) → 0<H → H≤F →
      2*H^2≤(cap X:ℝ)^(19/200:ℝ) →
      (∀ j<J, 4*(((F*2^j:ℕ):ℝ)*H)^2≤2*(cap X)) →
      let B := 2*v.hi+1
      (∑ i ∈ windowBoxIndices B K, ∑ q ∈ Icc 1 D,
        classError (groupedWindowBox X (2*v.lo+1) B K one i) coordinateProduct q (a q)) ≤
        (((B.log2+1)*K:ℕ):ℝ) *
          (C₁*(cap X)/log (cap X)^k + J*((harmonic D:ℝ)^2*(4*C₂*(cap X)/H))) := by
  obtain ⟨C₁,C₂,h₁,h₂,h⟩ := window_box_budget k r
  refine ⟨C₁,C₂,h₁,h₂,?_⟩
  filter_upwards [h] with X hx
  intro D F J K v one a H hK hF hFl hD hDJ ha hH hHF hrough hblocks B
  calc
    _ ≤ ∑ _i ∈ windowBoxIndices B K, (C₁*(cap X)/log (cap X)^k +
        J*((harmonic D:ℝ)^2*(4*C₂*(cap X)/H))) :=
      sum_le_sum fun i _ => hx D F J K v one i a H hK hF hFl hD hDJ ha hH hHF hrough hblocks
    _ = _ := by rw [sum_const, nsmul_eq_mul, windowBox_count]

/-- Uniform assembly for the maximum reduced-class error on either raw
prime-triple support. All terms depend only on the scale and grid parameters. -/
theorem raw_max_box_budget (k r : ℕ) :
    ∃ C₁ C₂ : ℝ, 0<C₁ ∧ 0<C₂ ∧ ∀ᶠ X : ℕ in atTop, ∀ (D F J K : ℕ)
      (v : Window X) (one : Bool) (H : ℝ),
      0<K → 1≤F → (F:ℝ)≤log (cap X)^r → (D:ℝ)≤sqrt (cap X) → D≤F*2^J →
      0<H → H≤F →
      2*H^2≤(cap X:ℝ)^(19/200:ℝ) →
      (∀ j<J, 4*(((F*2^j:ℕ):ℝ)*H)^2≤2*(cap X)) →
      let B := 2*v.hi+1
      (∑ q ∈ Icc 1 D, maxReducedError (raw v (if one then 1 else 0)) q) ≤
        (((B.log2+1)*K:ℕ):ℝ) *
          (C₁*(cap X)/log (cap X)^k + J*((harmonic D:ℝ)^2*(4*C₂*(cap X)/H))) +
          3*(((2*(B/K)+1:ℕ):ℝ)*(harmonic D:ℝ)^2+2*D) +
          5*(cap X:ℝ)^(27/32:ℝ) := by
  obtain ⟨C₁,C₂,h₁,h₂,h⟩ := window_boxes_budget k r
  refine ⟨C₁,C₂,h₁,h₂,?_⟩
  filter_upwards [h,raw_max_boxes_total] with X hx hraw
  intro D F J K v one H hK hF hFl hD hDJ hH hHF hrough hblocks B
  let S := raw v (if one then 1 else 0)
  have hX : (1:ℝ)≤cap X := by exact_mod_cast (show 1≤cap X by unfold cap; omega)
  have hsqrt : sqrt (cap X:ℝ)≤cap X := by
    rw [sqrt_eq_rpow]
    exact rpow_le_self_of_one_le hX (by norm_num)
  have hbox := hx D F J K v one (maxReducedSelector S) H hK hF hFl
    (by exact_mod_cast hD.trans hsqrt) hDJ
    (fun q hq => (maxReducedSelector_admissible S (mem_Icc.mp hq).1).2) hH hHF hrough hblocks
  have hmaster := hraw v one K D hK hD
  have hS : 0≤∑ q ∈ Icc 1 D, maxReducedError S q :=
    sum_nonneg fun q _ => maxReducedError_nonneg S q
  have hfactor : (1:ℝ)≤(if one then 1 else 3) := by cases one <;> norm_num
  have hrepeats : (if one then (0:ℝ) else 5*(cap X:ℝ)^(27/32:ℝ))≤5*(cap X:ℝ)^(27/32:ℝ) := by
    cases one
    · simp
    · simpa using (show (0:ℝ)≤5*(cap X:ℝ)^(27/32:ℝ) by positivity)
  exact (le_mul_of_one_le_left hS hfactor).trans
    (hmaster.trans (add_le_add (add_le_add hbox le_rfl) hrepeats))

end SGTripleDistribution

#print axioms SGTripleDistribution.actual_box_low_sum
#print axioms SGTripleDistribution.window_box_budget
#print axioms SGTripleDistribution.window_boxes_budget
#print axioms SGTripleDistribution.raw_max_box_budget

namespace SGTripleDistribution

open Finset Real Filter SophieGermain SGTripleBVParameters

/-- For either triple population, sum the largest discrepancy over reduced
classes for every modulus through a fixed power strictly below one half. -/
theorem raw_fixed_power_distribution (A : ℕ) {β : ℝ} (hβ : 0<β) (hb : β<1/2) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ (v : Window X) (one : Bool),
      (∑ m ∈ Icc 1 ⌊(cap X:ℝ)^β⌋₊, maxReducedError (raw v (if one then 1 else 0)) m)
        ≤ C*(cap X)/(log (cap X))^A := by
  obtain ⟨c,d,hc,hd,hbudget⟩ := raw_max_box_budget (splitExponent A) (splitExponent A+1)
  have ht : Tendsto cap atTop atTop :=
    tendsto_atTop_mono (fun X => (by unfold cap; omega : X ≤ cap X)) tendsto_id
  refine ⟨8*(c+64*d)+43,by positivity,?_⟩
  filter_upwards [hbudget,ht.eventually (eventual_geometry A hβ hb),
    ht.eventually (eventual_costs A hβ hb),ht.eventually
      (Chen.eventually_const_mul_log_pow_le_rpow 5 A (by norm_num : (0:ℝ)<5/32))]
    with X hbox hgeom hcost hlog
  intro v one
  let x := cap X
  let L := log (x:ℝ)
  let D := ambientLevel β x
  let J := blockCount β x
  let K := boxRefinement A x
  let B := 2*v.hi+1
  obtain ⟨hL,hK,hF,hFl,_,_,hroot,hDJ,hH,hHF,hrough,hblocks⟩ := hgeom
  obtain ⟨hJ,hharm,hlevel,hone,hB⟩ := hcost
  have hx : (0:ℝ)<x := by exact_mod_cast (show 0<x by dsimp [x,cap]; omega)
  have hL₁ : 1≤L := by change 2≤L at hL; linarith
  have hLp : 0<L := zero_lt_one.trans_le hL₁
  have hBx : B≤x := by have hv := v.right; dsimp [B,x,cap]; omega
  obtain ⟨hn,hstrip⟩ := hB B (by dsimp [B]; omega) hBx
  have hrep : 5*(x:ℝ)^(27/32:ℝ) ≤ x/L^A := by
    apply (le_div_iff₀ (pow_pos hLp _)).mpr
    calc
      _ = (x:ℝ)^(27/32:ℝ)*(5*L^A) := by ring
      _ ≤ (x:ℝ)^(27/32:ℝ)*(x:ℝ)^(5/32:ℝ) :=
        mul_le_mul_of_nonneg_left hlog (rpow_nonneg hx.le _)
      _ = _ := by rw [←rpow_add hx]; norm_num
  have h := hbox D (conductorCut A x) J K v one (saving A x)
    hK hF hFl hroot hDJ hH hHF hrough hblocks
  apply h.trans
  simpa only [B,K,D,J,L,saving,x,splitExponent,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
    (triple_budget_cost A hL₁ hx.le hc.le hd.le (Nat.cast_nonneg J)
      (by rw [← Chen.lemma6_sum_Icc_inv_eq_harmonic]; positivity : (0:ℝ) ≤ (harmonic D:ℝ))
      hn hJ hharm hstrip hlevel hone hrep)

/-- The two distribution hypotheses formerly needed for the lower bound for W. -/
theorem raw_reduced_distribution (v : (X : ℕ) → Window X) (j : ℕ)
    (hv : InverseLogWindows v j) {Q : ℕ} (hQ : 0<Q) (one : Bool)
    {a : ℝ} (ha : 0<a) (ha' : a<1/4) : ReducedBV v Q (if one then 1 else 0) a := by
  obtain ⟨C,hC,h⟩ := raw_fixed_power_distribution (j+3)
    (by linarith : 0<a+1/4) (by linarith : a+1/4<1/2)
  exact reducedBV_of_fixed_power v j hv hQ _ ha ha'
    (fun X => maxReducedError (raw (v X) _)) (fun _ _ => maxReducedError_nonneg _ _)
    (Eventually.of_forall fun _ => maxReducedError_bounds _) hC.le
    (h.mono fun X hX => hX (v X) one)

/-- The original weighted lower estimate on every admissible window family. -/
theorem original_W_window_lower (v : (X : ℕ) → Window X) (j : ℕ)
    (hv : InverseLogWindows v j) {Q c : ℕ} (hQ : 0<Q) (he : 2∣Q)
    (hc : c.Coprime Q) (hcl : c<Q) (had : (2*c+1).Coprime Q) :
    Lower (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).W) lowerCoeff :=
  original_W_lower_of_triple_distribution v j hv hQ he hc hcl had
    (fun _ ha ha' => raw_reduced_distribution v j hv hQ true ha ha')
    (fun _ ha ha' => raw_reduced_distribution v j hv hQ false ha ha')

/-- Both weighted analytic estimates hold unconditionally. -/
theorem weighted_analytic_target : AnalyticTarget := by
  intro Q c hQ h12 hcl had v j hv
  obtain ⟨hc,hc'⟩ := Nat.coprime_mul_iff_left.mp had
  have he : 2∣Q := dvd_trans (by decide : 2∣12) h12
  exact ⟨original_W_window_lower v j hv hQ he hc hcl hc',
    SGDirectRosser.original_Ew_window_upper v j hv hQ he hc hcl hc'⟩

end SGTripleDistribution

#print axioms SGTripleDistribution.raw_fixed_power_distribution
#print axioms SGTripleDistribution.raw_reduced_distribution
#print axioms SGTripleDistribution.original_W_window_lower
#print axioms SGTripleDistribution.weighted_analytic_target
