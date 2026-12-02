import TripleProgressions
import TripleCharacters
import ChenTheorem.Lemma5.EulerPenalty
import TripleMass

namespace SGTripleDistribution

open Finset Real SophieGermain

/-- The repeated products subtracted from the all-high convolution. -/
noncomputable def repeatedRows {X : ℕ} (v : Window X) : Finset ℕ := by
  classical
  exact (Ioc (2*v.lo+1) (2*v.hi+1)).filter (fun n => n%2=1 ∧ groupedRepeated X n)

private theorem repeated_geometry {x p s : ℕ} (hx : 0 < x) (hp : x^5 ≤ p^16)
    (hs : x^5 ≤ s^16) (hprod : p*p*s ≤ x) :
    (x:ℝ)^(5/16:ℝ) ≤ p ∧ (p:ℝ) ≤ (x:ℝ)^(11/32:ℝ) := by
  have h32 : p^32*x^5 ≤ x^11*x^5 := calc
    _ ≤ p^32*s^16 := Nat.mul_le_mul_left _ hs
    _ = (p*p*s)^16 := by ring
    _ ≤ x^16 := Nat.pow_le_pow_left hprod _
    _ = _ := by ring
  have hc : p^32 ≤ x^11 := Nat.le_of_mul_le_mul_right h32 (pow_pos hx _)
  constructor
  · rw [← rpow_le_rpow_iff (rpow_nonneg (Nat.cast_nonneg x) _) (Nat.cast_nonneg p)
      (by norm_num : (0:ℝ)<16), ← rpow_mul (Nat.cast_nonneg x), show (5/16:ℝ)*16=5 by norm_num]
    exact_mod_cast hp
  · rw [← rpow_le_rpow_iff (Nat.cast_nonneg p) (rpow_nonneg (Nat.cast_nonneg x) _)
      (by norm_num : (0:ℝ)<32), ← rpow_mul (Nat.cast_nonneg x), show (11/32:ℝ)*32=11 by norm_num]
    exact_mod_cast hc

private theorem cofactor_class_card (Y c m a : ℕ) (ha : a.Coprime m) :
    ((Ioc 0 Y).filter (fun s => c*s ≡ a [MOD m])).card ≤ Y/m+1 := by
  let T := (Ioc 0 Y).filter (fun s => c*s ≡ a [MOD m])
  have H : T.card ≤ (range (Y/m+1)).card := by
    apply card_le_card_of_injOn (fun s => s/m)
    · intro s hs
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Ioc.mp (mem_filter.mp hs).1).2))
    · intro u hu w hw he
      have huu : c*u ≡ a [MOD m] := (mem_filter.mp hu).2
      have hww : c*w ≡ a [MOD m] := (mem_filter.mp hw).2
      have hcop : (c*u).Coprime m := huu.gcd_eq.trans ha
      have hres := (huu.trans hww.symm).cancel_left_of_coprime
        (Nat.coprime_mul_iff_left.mp hcop).1.symm
      change u%m=w%m at hres
      change u/m=w/m at he
      rw [← Nat.mod_add_div u m, ← Nat.mod_add_div w m, hres, he]
  simpa only [card_range] using H

/-- A uniform cap on all unit residue counts also bounds their mean and hence
their discrepancy. -/
private theorem boundsReduced_of_unit_cap (S : Finset ℕ) (E : ℕ → ℝ)
    (h : ∀ m a : ℕ, 0<m → a<m → a.Coprime m →
      ((S.filter (fun n => n ≡ a [MOD m])).card:ℝ) ≤ E m) : BoundsReduced S E := by
  classical
  intro m a hm ha hac
  let U := (range m).filter m.Coprime
  let T := S.filter (fun n => n.Coprime m)
  have hmem : ∀ n ∈ T, n%m ∈ U := by
    intro n hn
    have he : n%m ≡ n [MOD m] := Nat.mod_mod _ _
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),
      (show (n%m).Coprime m from he.gcd_eq.trans (mem_filter.mp hn).2).symm⟩
  have hmean : (T.card:ℝ) ≤ (m.totient:ℝ)*E m := calc
    _ = ∑ b ∈ U, ((T.filter (fun n => n%m=b)).card:ℝ) := by
      exact_mod_cast card_eq_sum_card_fiberwise (s:=T) (t:=U) (f:=fun n => n%m) hmem
    _ ≤ ∑ _b ∈ U, E m := by
      apply sum_le_sum
      intro b hb
      obtain ⟨hh,hc⟩ := mem_filter.mp hb
      have hbm := mem_range.mp hh
      apply le_trans _ (h m b hm hbm hc.symm)
      apply Nat.cast_le.mpr (card_le_card ?_)
      intro n hn
      obtain ⟨hnT,hnb⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨(mem_filter.mp hnT).1,(show n%m=b%m by rw [Nat.mod_eq_of_lt hbm]; exact hnb)⟩
    _ = _ := by simp [U, Nat.totient_eq_card_coprime, nsmul_eq_mul]
  have hφ : (0:ℝ)<m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hmean' : (T.card:ℝ)/m.totient ≤ E m := (div_le_iff₀ hφ).mpr (by simpa [mul_comm] using hmean)
  change |_-(T.card:ℝ)/m.totient| ≤ E m
  rw [abs_le]
  constructor
  · linarith only [hmean', show 0 ≤ ((S.filter (fun n => n ≡ a [MOD m])).card:ℝ) by positivity]
  · linarith only [h m a hm ha hac, show 0 ≤ (T.card:ℝ)/m.totient by positivity]

private theorem square_cover_class {S : Finset ℕ} {x M U : ℕ} (hMU : M≤U) (hM : 0<M)
    (hs : ∀ n∈S, ∃ p∈Ioc M U, ∃ s, 0<s ∧ p^2*s=n ∧ n≤x) (m a : ℕ) (ha : a.Coprime m) :
    ((S.filter (fun n => n ≡ a [MOD m])).card:ℝ) ≤ (x:ℝ)/M/m+U := by
  classical
  let Q (p : ℕ) := (Ioc 0 (x/p^2)).filter (fun s => p^2*s ≡ a [MOD m])
  let B (p : ℕ) := (Q p).image (fun s => p^2*s)
  have cover : S.filter (fun n => n ≡ a [MOD m]) ⊆ (Ioc M U).biUnion B := by
    intro n hn
    obtain ⟨hnS,ha'⟩ := mem_filter.mp hn
    obtain ⟨p,hp,s,hs0,he,hnx⟩ := hs n hnS
    have hp0 : 0<p := hM.trans (mem_Ioc.mp hp).1
    apply mem_biUnion.mpr
    refine ⟨p,hp,mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hs0,?_⟩,he ▸ ha'⟩,he⟩⟩
    apply (Nat.le_div_iff_mul_le (pow_pos hp0 2)).mpr
    simpa [mul_comm] using he.le.trans hnx
  have hc : ((S.filter (fun n => n ≡ a [MOD m])).card : ℝ) ≤
      ∑ p ∈ Ioc M U, (((x/p^2)/m+1:ℕ):ℝ) := by
    exact_mod_cast ((card_le_card cover).trans card_biUnion_le).trans
      (sum_le_sum (fun p _ => (show (B p).card ≤ (Q p).card from card_image_le).trans
        (cofactor_class_card (x/p^2) (p^2) m a ha)))
  refine hc.trans ?_
  calc
    _ ≤ ∑ p ∈ Ioc M U, (((x:ℝ)/m)*((p:ℝ)^2)⁻¹+1) := by
      apply sum_le_sum
      intro p _
      push_cast
      refine add_le_add ?_ le_rfl
      calc
        _ ≤ ((x/p^2:ℕ):ℝ)/m := Nat.cast_div_le
        _ ≤ ((x:ℝ)/(p:ℝ)^2)/m := div_le_div_of_nonneg_right
          (by rw [← Nat.cast_pow]; exact Nat.cast_div_le) (Nat.cast_nonneg m)
        _ = _ := by ring
    _ = ((x:ℝ)/m) * (∑ p ∈ Ioc M U, ((p:ℝ)^2)⁻¹) + ((U-M:ℕ):ℝ) := by
      rw [sum_add_distrib, ← mul_sum]
      simp
    _ ≤ ((x:ℝ)/m) * ((M:ℝ)⁻¹-(U:ℝ)⁻¹) + U := add_le_add
      (mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub hM.ne' hMU) (by positivity))
      (by exact_mod_cast Nat.sub_le U M)
    _ ≤ _ := by
      rw [show (x:ℝ)/M/m = ((x:ℝ)/m)*(M:ℝ)⁻¹ by ring]
      gcongr
      exact sub_le_self _ (by positivity)

/-- The geometric low and high cutoffs give a single discrepancy majorant for
the repeated part of the actual grouped convolution, uniformly in every modulus. -/
theorem repeat_boundsReduced {X : ℕ} (v : Window X) {M U : ℕ}
    (hM : 0<M) (hMU : M≤U) (hl : (M:ℝ)<(cap X:ℝ)^(5/16:ℝ))
    (hu : ⌊(cap X:ℝ)^(11/32:ℝ)⌋₊ ≤ U) :
    BoundsReduced (repeatedRows v) (fun m => (cap X:ℝ)/M/m+U) := by
  classical
  apply boundsReduced_of_unit_cap
  intro m a _ _ ha
  apply square_cover_class hMU hM _ m a ha
  intro n hn
  obtain ⟨hi,_,p,s,_,hs,_,hP,hS,he⟩ := mem_filter.mp hn
  have hncap : n≤cap X := (mem_Ioc.mp hi).2.trans (by have := v.right; unfold cap; omega)
  obtain ⟨hpl,hpu⟩ := repeated_geometry (x:=cap X) (by unfold cap; omega) hP hS (he.le.trans hncap)
  refine ⟨p,mem_Ioc.mpr ⟨by exact_mod_cast hl.trans_le hpl,(Nat.le_floor hpu).trans hu⟩,
    s,hs.pos,by simpa [sq] using he,hncap⟩

theorem repeat_total (x M U D : ℕ) :
    (∑ m ∈ Icc 1 D, ((x:ℝ)/M/m+U)) ≤ ((x:ℝ)/M)*(harmonic D:ℝ)+(D:ℝ)*U := by
  rw [sum_add_distrib, harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
  simp [div_eq_mul_inv, nsmul_eq_mul]

/-- Uniform discrepancy coefficient, with both exponents taken from the two
high-prime cutoffs in the actual repeated products. -/
noncomputable def repeatError (X m : ℕ) : ℝ :=
  4*(cap X:ℝ)^(11/16:ℝ)/m + (cap X:ℝ)^(11/32:ℝ)

theorem repeatedRows_bound {X : ℕ} (v : Window X) (hz : 4 ≤ (cap X:ℝ)^(5/16:ℝ)) :
    BoundsReduced (repeatedRows v) (repeatError X) := by
  let x : ℝ := cap X
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1≤cap X by unfold cap; omega)
  have hx0 := zero_lt_one.trans_le hx
  let z := x^(5/16:ℝ)
  let M := ⌊z/2⌋₊
  let U := ⌊x^(11/32:ℝ)⌋₊
  have hz' : 4≤z := hz
  have hmle : (M:ℝ) ≤ z/2 := Nat.floor_le (by linarith)
  have hmhi : z/2 < (M:ℝ)+1 := Nat.lt_floor_add_one _
  have hmlo : z/4 ≤ (M:ℝ) := by linarith
  have hMpos : (0:ℝ)<M := by linarith
  have hUle : (U:ℝ) ≤ x^(11/32:ℝ) := Nat.floor_le (rpow_nonneg hx0.le _)
  have hMU : M ≤ U := Nat.le_floor (hmle.trans ((by linarith : z/2 ≤ z).trans
    (rpow_le_rpow_of_exponent_le hx (by norm_num : (5/16:ℝ) ≤ 11/32))))
  have he : x/M ≤ 4*x^(11/16:ℝ) := by
    apply (div_le_iff₀ hMpos).mpr
    calc
      x = x^(11/16:ℝ)*z := by
        dsimp [z]
        rw [← rpow_add hx0]
        norm_num
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hmlo (rpow_nonneg hx0.le (11/16))]
  have hh := repeat_boundsReduced v (M:=M) (U:=U) (by exact_mod_cast hMpos) hMU
    (by change (M:ℝ)<z; linarith) le_rfl
  intro m a hm ha hc
  exact (hh m a hm ha hc).trans (add_le_add (div_le_div_of_nonneg_right he (Nat.cast_nonneg m)) hUle)

/-- In the full range of moduli up to the square root the total discrepancy
of the repeated products has a fixed power saving. -/
theorem repeat_sum_power :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ D : ℕ, (D:ℝ) ≤ sqrt (cap X) →
      (∑ m ∈ Icc 1 D, repeatError X m) ≤ 5*(cap X:ℝ)^(27/32:ℝ) := by
  have hcap : Filter.Tendsto cap Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun X => (by unfold cap; omega : X ≤ cap X)) Filter.tendsto_id
  have hab := Chen.eventually_const_mul_log_pow_le_rpow 2 1 (show (0:ℝ)<5/32 by norm_num)
  have hlog := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcap)).eventually_ge_atTop 1
  filter_upwards [hcap.eventually hab,hlog] with X hs hL
  intro D hD
  let x : ℝ := cap X
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1≤cap X by unfold cap; omega)
  have hx0 := zero_lt_one.trans_le hx
  by_cases hpos : D=0
  · simp [hpos]
    positivity
  have hDpos : (0:ℝ)<D := by exact_mod_cast Nat.pos_of_ne_zero hpos
  have hDx : (D:ℝ) ≤ x := hD.trans (by rw [sqrt_eq_rpow]; exact rpow_le_self_of_one_le hx (by norm_num))
  have hH : (harmonic D:ℝ) ≤ x^(5/32:ℝ) := by
    have hLD := log_le_log hDpos hDx
    have hh := harmonic_le_one_add_log D
    change 2*log x^1 ≤ x^(5/32:ℝ) at hs
    change 1 ≤ log x at hL
    rw [pow_one] at hs
    linarith
  have he : (∑ m ∈ Icc 1 D, repeatError X m) =
      (4*x^(11/16:ℝ))*(harmonic D:ℝ)+(D:ℝ)*x^(11/32:ℝ) := by
    simp [repeatError,x,harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum, div_eq_mul_inv, sum_add_distrib, nsmul_eq_mul]
  rw [he]
  calc
    _ ≤ 4*x^(11/16:ℝ)*x^(5/32:ℝ) + sqrt x*x^(11/32:ℝ) := add_le_add
      (mul_le_mul_of_nonneg_left hH (by positivity)) (mul_le_mul_of_nonneg_right hD (rpow_nonneg hx0.le _))
    _ = _ := by
      rw [mul_assoc, ← rpow_add hx0, sqrt_eq_rpow, ← rpow_add hx0]
      norm_num [x]
      ring

theorem repeated_window_distribution :
    ∀ᶠ X : ℕ in Filter.atTop, (∀ v : Window X, BoundsReduced (repeatedRows v) (repeatError X)) ∧
      ∀ D : ℕ, (D:ℝ) ≤ sqrt (cap X) →
        (∑ m ∈ Icc 1 D, repeatError X m) ≤ 5*(cap X:ℝ)^(27/32:ℝ) := by
  have hcap : Filter.Tendsto (fun X : ℕ => (cap X:ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun X => by exact_mod_cast (show X≤cap X by unfold cap; omega))
      tendsto_natCast_atTop_atTop
  filter_upwards [repeat_sum_power,
    ((tendsto_rpow_atTop (show (0:ℝ)<5/16 by norm_num)).comp hcap).eventually_ge_atTop 4]
    with X hD hz
  exact ⟨fun v => repeatedRows_bound v hz, hD⟩

/-- The repeated correction permits every fixed inverse-logarithmic saving. -/
theorem repeated_window_log_saving (K : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, (∀ v : Window X, BoundsReduced (repeatedRows v) (repeatError X)) ∧
      ∀ D : ℕ, (D:ℝ) ≤ sqrt (cap X) →
        (∑ m ∈ Icc 1 D, repeatError X m) ≤ (cap X:ℝ)/log (cap X)^K := by
  have hcap : Filter.Tendsto cap Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun X => (by unfold cap; omega : X ≤ cap X)) Filter.tendsto_id
  filter_upwards [repeated_window_distribution, Filter.eventually_ge_atTop (1:ℕ),
    hcap.eventually (Chen.eventually_const_mul_log_pow_le_rpow 5 K (show (0:ℝ)<5/32 by norm_num))]
    with X h hX hlog
  refine ⟨h.1, fun D hD => (h.2 D hD).trans ?_⟩
  have hx : (1:ℝ) < cap X := by exact_mod_cast (show 1<cap X by unfold cap; omega)
  have hx0 := zero_lt_one.trans hx
  apply (le_div_iff₀ (pow_pos (log_pos hx) K)).mpr
  calc
    _ = (cap X:ℝ)^(27/32:ℝ)*(5*log (cap X)^K) := by ring
    _ ≤ (cap X:ℝ)^(27/32:ℝ)*(cap X:ℝ)^(5/32:ℝ) :=
      mul_le_mul_of_nonneg_left hlog (rpow_nonneg hx0.le _)
    _ = _ := by rw [← rpow_add hx0]; norm_num

end SGTripleDistribution

#print axioms SGTripleDistribution.repeat_boundsReduced
#print axioms SGTripleDistribution.repeat_total
#print axioms SGTripleDistribution.repeatedRows_bound
#print axioms SGTripleDistribution.repeat_sum_power
#print axioms SGTripleDistribution.repeated_window_distribution
#print axioms SGTripleDistribution.repeated_window_log_saving

namespace SGTripleDistribution

open Finset SophieGermain

/-- Each dyadic interval for the grouped factor m is divided into K equal
real-width bins. The key uses integer division to implement half-open bins. -/
def windowBoxKey (K m : ℕ) : ℕ × ℕ :=
  (m.log2, K*m/2^m.log2-K)

def windowBoxIndices (B K : ℕ) : Finset (ℕ × ℕ) :=
  range (B.log2+1) ×ˢ range K

/-- The independent singleton and grouped-factor conditions define a Cartesian
box. Its second coordinate is m, which in the convolution is the product t*u. -/
def windowProductBox (A B K : ℕ) (i : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 B).filter fun s => K*A < s*((K+i.2+1)*2^i.1) ∧ s*((K+i.2)*2^i.1) ≤ K*B) ×ˢ
  ((Icc 1 B).filter fun m => windowBoxKey K m=i)

theorem windowBox_count (B K : ℕ) : (windowBoxIndices B K).card=(B.log2+1)*K := by
  simp [windowBoxIndices]

private theorem bin_geometry {K m : ℕ} (hK : 0<K) (hm : 0<m) :
    let i := windowBoxKey K m
    i.2<K ∧ (K+i.2)*2^i.1 ≤ K*m ∧ K*m < (K+i.2+1)*2^i.1 := by
  let b := 2^m.log2
  let d := K*m/b
  have hb : 0<b := pow_pos (by decide) _
  have h₁ : b≤m := Nat.log2_self_le hm.ne'
  have h₂ : m<b*2 := by simpa [b,pow_succ] using (Nat.lt_log2_self (n:=m))
  have hd : K≤d := (Nat.le_div_iff_mul_le hb).mpr (Nat.mul_le_mul_left K h₁)
  have hd' : d<2*K := (Nat.div_lt_iff_lt_mul hb).mpr (by
    have h := Nat.mul_lt_mul_of_pos_left h₂ hK
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h)
  have he : K+(d-K)=d := by omega
  change d-K<K ∧ (K+(d-K))*b≤K*m ∧ K*m<(K+(d-K)+1)*b
  rw [he]
  exact ⟨by omega,Nat.div_mul_le_self _ _,
    (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self d)⟩

theorem windowBoxKey_mem {K m B : ℕ} (hK : 0<K) (hm : 0<m) (hmB : m≤B) :
    windowBoxKey K m ∈ windowBoxIndices B K := by
  have hlog : m.log2 ≤ B.log2 :=
    (Nat.le_log2 (hm.trans_le hmB).ne').mpr ((Nat.log2_self_le hm.ne').trans hmB)
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hlog),
    mem_range.mpr (bin_geometry hK hm).1⟩

/-- Distinct boxes are disjoint even before imposing primality or factor bands. -/
theorem windowProductBox_disjoint (A B K : ℕ) {i j : ℕ × ℕ} (hij : i≠j) :
    Disjoint (windowProductBox A B K i) (windowProductBox A B K j) := by
  apply disjoint_left.mpr
  intro z hi hj
  exact hij ((mem_filter.mp (mem_product.mp hi).2).2.symm.trans (mem_filter.mp (mem_product.mp hj).2).2)

/-- Every positive pair in the product window belongs to its own geometric box. -/
theorem windowProductBox_cover {A B K s m : ℕ} (hK : 0<K) (hs : 0<s) (hm : 0<m)
    (hw : s*m ∈ Ioc A B) :
    windowBoxKey K m ∈ windowBoxIndices B K ∧
      (s,m) ∈ windowProductBox A B K (windowBoxKey K m) := by
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hw
  have hsB := (Nat.le_mul_of_pos_right s hm).trans hhi
  have hmB := (Nat.le_mul_of_pos_left m hs).trans hhi
  obtain ⟨_,h₁,h₂⟩ := bin_geometry hK hm
  refine ⟨windowBoxKey_mem hK hm hmB,mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hs,hsB⟩,?_,?_⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,hmB⟩,rfl⟩⟩⟩
  · exact (Nat.mul_lt_mul_of_pos_left hlo hK).trans
      (by simpa only [Nat.mul_left_comm] using Nat.mul_lt_mul_of_pos_left h₂ hs)
  · exact (Nat.mul_le_mul_left s h₁).trans
      (by simpa only [Nat.mul_left_comm] using Nat.mul_le_mul_left K hhi)

/-- Products in excess of the exact window are confined to two integer endpoint
strips. Their widths are at most B/K+1 and B/K, independent of the box. -/
theorem windowProductBox_excess {A B K s m : ℕ} {i : ℕ × ℕ} (hK : 0<K)
    (hb : (s,m) ∈ windowProductBox A B K i) (hout : s*m ∉ Ioc A B) :
    s*m ∈ Ioc (A-(B/K+1)) A ∪ Ioc B (B+B/K) := by
  obtain ⟨hs',hm'⟩ := mem_product.mp hb
  obtain ⟨hsI,hlo,hhi⟩ := mem_filter.mp hs'
  obtain ⟨hmI,hi⟩ := mem_filter.mp hm'
  subst i
  obtain ⟨_,h₁,h₂⟩ := bin_geometry hK (mem_Icc.mp hmI).1
  let i := windowBoxKey K m
  let b := 2^i.1
  let P := s*((K+i.2)*b)
  have hlow : K*A < P+s*b := by
    change K*A<s*((K+i.2+1)*b) at hlo
    calc _ < _ := hlo
         _ = _ := by unfold P; ring
  have hhigh : P≤K*B := hhi
  have hsb : s*b≤B := Nat.le_of_mul_le_mul_left (by
    calc
      K*(s*b) = s*(K*b) := by ring
      _ ≤ P := Nat.mul_le_mul_left s (Nat.mul_le_mul_right b (Nat.le_add_right K i.2))
      _ ≤ K*B := hhigh) hK
  have h₃ : P≤K*(s*m) := by
    change (K+i.2)*b≤K*m at h₁
    exact (Nat.mul_le_mul_left s h₁).trans_eq (by ring)
  have h₄ : K*(s*m)<P+s*b := by
    change K*m<(K+i.2+1)*b at h₂
    calc
      K*(s*m)=s*(K*m) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left h₂ (mem_Icc.mp hsI).1
      _ = _ := by unfold P; ring
  have hL := hlow.trans_le (Nat.add_le_add h₃ hsb)
  have hH := h₄.trans_le (Nat.add_le_add hhigh hsb)
  have hdiff₁ : A-s*m ≤ B/K := (Nat.le_div_iff_mul_le hK).mpr (by
    rw [Nat.sub_mul,Nat.mul_comm A K,Nat.mul_comm (s*m) K]
    omega)
  have hdiff₂ : s*m-B ≤ B/K := (Nat.le_div_iff_mul_le hK).mpr (by
    rw [Nat.sub_mul,Nat.mul_comm B K,Nat.mul_comm (s*m) K]
    omega)
  have hpos : 0<s*m := Nat.mul_pos (mem_Icc.mp hsI).1 (mem_Icc.mp hmI).1
  simp only [mem_union,mem_Ioc] at hout ⊢
  omega

/-- The arithmetic filters on each coordinate of the grouped box. -/
def boxSingleton (X : ℕ) (one : Bool) (s : ℕ) : Prop :=
  s.Prime ∧ (if one then (cap X)^19≤s^200 ∧ s^16<(cap X)^5 else (cap X)^5≤s^16)

/-- Product boxes after imposing the singleton and semiprime conditions,
including independent parity conditions on the two factors of an odd product. -/
noncomputable def groupedWindowBox (X A B K : ℕ) (one : Bool) (i : ℕ × ℕ) :
    Finset (ℕ × ℕ) := by
  classical
  exact ((Icc 1 B).filter fun s => boxSingleton X one s ∧ s%2=1 ∧
    K*A<s*((K+i.2+1)*2^i.1) ∧ s*((K+i.2)*2^i.1)≤K*B) ×ˢ
    ((Icc 1 B).filter fun m => groupedHighPair X m ∧ m%2=1 ∧ windowBoxKey K m=i)

private theorem grouped_box_mem {X A B K s m : ℕ} {one : Bool} {i : ℕ × ℕ} :
    (s,m) ∈ groupedWindowBox X A B K one i ↔ (s,m) ∈ windowProductBox A B K i ∧
      boxSingleton X one s ∧ s%2=1 ∧ groupedHighPair X m ∧ m%2=1 := by
  classical
  simp only [groupedWindowBox,windowProductBox,mem_product,mem_filter]
  tauto

/-- Every grouped representation of an actual odd window value enters the unique
box for its semiprime cofactor, with both original window endpoints. -/
theorem groupedWindowBox_cover {X K n s : ℕ} (v : Window X) (one : Bool) (hK : 0<K)
    (hn : n ∈ Ioc (2*v.lo+1) (2*v.hi+1)) (ho : n%2=1)
    (hs : s ∈ groupedSingletons X n one) :
    ∃! i : ℕ × ℕ, i ∈ windowBoxIndices (2*v.hi+1) K ∧
      (s,n/s) ∈ groupedWindowBox X (2*v.lo+1) (2*v.hi+1) K one i := by
  classical
  obtain ⟨hfac,hband,hpair⟩ := mem_filter.mp hs
  have hm := List.mem_toFinset.mp hfac
  have hsp := Nat.prime_of_mem_primeFactorsList hm
  have hd := Nat.dvd_of_mem_primeFactorsList hm
  have he : s*(n/s)=n := by rw [Nat.mul_comm,Nat.div_mul_cancel hd]
  have hpos : 0<n/s := Nat.pos_of_ne_zero (by
    have hnpos : 0<n := by have := (mem_Ioc.mp hn).1; omega
    intro hz
    rw [hz,mul_zero] at he
    omega)
  have hod : s%2=1 ∧ (n/s)%2=1 := by
    rw [←he,Nat.mul_mod] at ho
    have h₁ := Nat.mod_lt s (by decide : 0<2)
    have h₂ := Nat.mod_lt (n/s) (by decide : 0<2)
    by_cases hs0 : s%2=0 <;> by_cases hm0 : (n/s)%2=0 <;> simp_all
  obtain ⟨hi,hbox⟩ := windowProductBox_cover hK hsp.pos hpos (he.symm ▸ hn)
  refine ⟨windowBoxKey K (n/s),⟨hi,grouped_box_mem.mpr ⟨hbox,⟨hsp,hband⟩,hod.1,hpair,hod.2⟩⟩,?_⟩
  intro j hj
  exact (mem_filter.mp (mem_product.mp (grouped_box_mem.mp hj.2).1).2).2.symm

/-- The distinct excess products of any collection of the arithmetic boxes are
confined to the same two strips, regardless of the mark class. -/
theorem groupedWindowBox_excess {X A B K : ℕ} (one : Bool) (I : Finset (ℕ×ℕ)) (hK : 0<K) :
    ((I.biUnion (groupedWindowBox X A B K one)).image (fun z => z.1*z.2) \ Ioc A B) ⊆
      Ioc (A-(B/K+1)) A ∪ Ioc B (B+B/K) := by
  intro n hn
  obtain ⟨him,ho⟩ := mem_sdiff.mp hn
  obtain ⟨⟨s,m⟩,hz,rfl⟩ := mem_image.mp him
  obtain ⟨i,_,hbox⟩ := mem_biUnion.mp hz
  exact windowProductBox_excess hK (grouped_box_mem.mp hbox).1 ho

end SGTripleDistribution

#print axioms SGTripleDistribution.windowBox_count
#print axioms SGTripleDistribution.windowProductBox_disjoint
#print axioms SGTripleDistribution.windowProductBox_cover
#print axioms SGTripleDistribution.windowProductBox_excess
#print axioms SGTripleDistribution.groupedWindowBox_cover
#print axioms SGTripleDistribution.groupedWindowBox_excess

namespace SGTripleDistribution

open Finset SophieGermain
open scoped Classical

def groupedProduct (z : ℕ × ℕ) := z.1*z.2

noncomputable def allWindowBoxPairs (X A B K : ℕ) (one : Bool) :=
  (windowBoxIndices B K).biUnion (groupedWindowBox X A B K one)

def oddProductWindow (A B : ℕ) := (Ioc A B).filter fun n => n%2=1

noncomputable def excessBoxPairs (X A B K : ℕ) (one : Bool) :=
  (allWindowBoxPairs X A B K one).filter fun z => groupedProduct z ∉ oddProductWindow A B

private theorem boxFacts {X A B K : ℕ} {one : Bool} {z : ℕ×ℕ}
    (hz : z ∈ allWindowBoxPairs X A B K one) :
    z.1.Prime ∧ z.1∈groupedSingletons X (groupedProduct z) one ∧
    groupedProduct z%2=1 ∧ groupedProduct z/z.1=z.2 := by
  classical
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
  obtain ⟨hs,hm⟩ := mem_product.mp hi
  obtain ⟨_,⟨hsp,hband⟩,hsodd,_⟩ := mem_filter.mp hs
  obtain ⟨_,hpair,hmod,_⟩ := mem_filter.mp hm
  have hquot : groupedProduct z/z.1=z.2 := Nat.mul_div_cancel_left _ hsp.pos
  have hpos := (mem_Icc.mp (mem_filter.mp hm).1).1
  have hfac : z.1∈(groupedProduct z).primeFactorsList := Nat.mem_primeFactorsList'.mpr
    ⟨hsp,dvd_mul_right _ _,(Nat.mul_pos hsp.pos hpos).ne'⟩
  exact ⟨hsp,mem_filter.mpr ⟨List.mem_toFinset.mpr hfac,hband,hquot ▸ hpair⟩,
    by simp [groupedProduct,Nat.mul_mod,hsodd,hmod],hquot⟩

private theorem grouped_singleton_limit (X n : ℕ) (one : Bool) : (groupedSingletons X n one).card≤3 := by
  classical
  by_cases h : (groupedSingletons X n one).Nonempty
  · obtain ⟨s,hs⟩ := h
    obtain ⟨hfac,_,t,u,ht,hu,_,_,_,hprod⟩ := mem_filter.mp hs
    have hf := List.mem_toFinset.mp hfac
    have hsp := Nat.prime_of_mem_primeFactorsList hf
    have hsN : s*(t*u)=n := by rw [hprod,mul_comm,Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactorsList hf)]
    have he := Nat.primeFactorsList_unique (n:=n) (l:=[s,t,u]) (by simpa using hsN) (by simp [hsp,ht,hu])
    exact ((card_le_card (filter_subset _ _)).trans (List.toFinset_card_le _)).trans_eq he.length_eq.symm
  · simp [not_nonempty_iff_eq_empty.mp h]

private theorem window_fiber {X K n : ℕ} (v : Window X) (one : Bool) (hK : 0<K)
    (hn : n ∈ oddProductWindow (2*v.lo+1) (2*v.hi+1)) :
    ((allWindowBoxPairs X (2*v.lo+1) (2*v.hi+1) K one).filter (fun z => groupedProduct z=n)).card =
      (groupedSingletons X n one).card := by
  classical
  obtain ⟨hin,hod⟩ := mem_filter.mp hn
  refine card_bij' (fun (z : ℕ×ℕ) _ => z.1) (fun s _ => (s,n/s)) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hm,he⟩ := mem_filter.mp hz
    exact he ▸ (boxFacts hm).2.1
  · intro s hs
    obtain ⟨i,⟨hi,hbox⟩,_⟩ := groupedWindowBox_cover v one hK hin hod hs
    have hd := Nat.dvd_of_mem_primeFactorsList (List.mem_toFinset.mp (mem_filter.mp hs).1)
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,hbox⟩,by
      change s*(n/s)=n
      rw [mul_comm,Nat.div_mul_cancel hd]⟩
  · intro z hz
    obtain ⟨hm,he⟩ := mem_filter.mp hz
    exact Prod.ext rfl (he ▸ (boxFacts hm).2.2.2)
  · intro s _
    rfl

theorem excessBoxPairs_multiplicity {X A B K : ℕ} (one : Bool) (n : ℕ) :
    ((excessBoxPairs X A B K one).filter (fun z => groupedProduct z=n)).card≤3 := by
  classical
  apply le_trans _ (grouped_singleton_limit X n one)
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    obtain ⟨hexc,he⟩ := mem_filter.mp hz
    exact he ▸ (boxFacts (mem_filter.mp hexc).1).2.1
  · intro z hz y hy he
    obtain ⟨hex,hx⟩ := mem_filter.mp hz
    obtain ⟨hey,hy⟩ := mem_filter.mp hy
    have hx' := ((boxFacts (mem_filter.mp hex).1).2.2.2).symm
    have hy' := (boxFacts (mem_filter.mp hey).1).2.2.2
    exact Prod.ext he (hx'.trans (by rw [hx,he,←hy]; exact hy'))

theorem excessBoxPairs_image {X A B K : ℕ} (one : Bool) (hK : 0<K) :
    (excessBoxPairs X A B K one).image groupedProduct ⊆
      Ioc (A-(B/K+1)) A ∪ Ioc B (B+B/K) := by
  intro n hn
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
  obtain ⟨hbox,he⟩ := mem_filter.mp hz
  apply groupedWindowBox_excess one (windowBoxIndices B K) hK
  exact mem_sdiff.mpr ⟨mem_image_of_mem _ hbox,
    fun h => he (mem_filter.mpr ⟨h,(boxFacts hbox).2.2.1⟩)⟩

private theorem allBoxSum {R : Type*} [AddCommMonoid R] {X A B K : ℕ} (one : Bool) (f : ℕ → R) :
    (∑ i ∈ windowBoxIndices B K, ∑ z ∈ groupedWindowBox X A B K one i, f (groupedProduct z)) =
      ∑ z ∈ allWindowBoxPairs X A B K one, f (groupedProduct z) := by
  classical
  symm
  apply sum_biUnion
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro z hi hj
  exact hij ((mem_filter.mp (mem_product.mp hi).2).2.2.2.symm.trans
    (mem_filter.mp (mem_product.mp hj).2).2.2.2)

/-- Exact weighted rectangle identity in the original window. The residual uses
the pairs in the two strips, with their multiplicities. -/
theorem groupedBox_partition {R : Type*} [Semiring R] {X K : ℕ} (v : Window X) (one : Bool)
    (hK : 0<K) (f : ℕ → R) :
    let A := 2*v.lo+1; let B := 2*v.hi+1
    (∑ i ∈ windowBoxIndices B K, ∑ z ∈ groupedWindowBox X A B K one i, f (groupedProduct z)) =
      (∑ n ∈ oddProductWindow A B, ((groupedSingletons X n one).card:R)*f n) +
      ∑ z ∈ excessBoxPairs X A B K one, f (groupedProduct z) := by
  classical
  intro A B
  let U := allWindowBoxPairs X A B K one
  let W := oddProductWindow A B
  have hfib : (∑ n ∈ W, ∑ z ∈ U with groupedProduct z=n, f (groupedProduct z)) =
      ∑ n ∈ W, ((groupedSingletons X n one).card:R)*f n := by
    apply sum_congr rfl
    intro n hn
    calc
      _ = ∑ _z ∈ U.filter (fun z => groupedProduct z=n), f n :=
        sum_congr rfl fun z hz => congrArg f (mem_filter.mp hz).2
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul]
        exact congrArg (fun c : ℕ => (c:R)*f n) (window_fiber v one hK hn)
  have hmap := sum_fiberwise_eq_sum_filter U W groupedProduct (fun z => f (groupedProduct z))
  rw [allBoxSum,←hfib,hmap]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

/-- Test a particular residue class against the uniform mean over reduced
residues before taking any absolute value or character expansion. -/
noncomputable def boxClassTest (m a n : ℕ) : ℝ :=
  (if n ≡ a [MOD m] then 1 else 0) -
    (if n.Coprime m then 1 else 0)/(m.totient:ℝ)

private theorem classTest_sum (S : Finset ℕ) (m a : ℕ) :
    (∑ n ∈ S, boxClassTest m a n) =
      ((S.filter (fun n => n ≡ a [MOD m])).card : ℝ) -
      ((S.filter (fun n => n.Coprime m)).card : ℝ)/(m.totient:ℝ) := by
  classical
  simp only [boxClassTest,sum_sub_distrib,←sum_div,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

private theorem strip_layers {V W m a : ℕ} (hVW : V≤W) (hm : 0<m) (ha : a<m)
    (hc : a.Coprime m) (weights : ℕ → ℕ) (hw : ∀ n, weights n≤3) :
    |∑ n ∈ Ioc V W, (weights n:ℝ)*boxClassTest m a n| ≤
      3*(((W-V:ℕ):ℝ)/m.totient+1) := by
  classical
  let E (k : ℕ) := (Ioc V W).filter fun n => k<weights n
  have hs : (∑ n ∈ Ioc V W, (weights n:ℝ)*boxClassTest m a n) =
      ∑ k ∈ range 3, ∑ n ∈ E k, boxClassTest m a n := by
    simp only [E,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    have hin := hw n
    interval_cases h : weights n <;> simp [sum_range_succ] <;> ring
  have hbound (k : ℕ) := subset_interval_BoundsReduced hVW
    (filter_subset (fun n => k<weights n) (Ioc V W)) m a hm ha hc
  rw [hs]
  calc
    _ ≤ ∑ k ∈ range 3, |∑ n ∈ E k, boxClassTest m a n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range 3, (((W-V:ℕ):ℝ)/m.totient+1) := sum_le_sum fun k _ => by
      rw [classTest_sum]
      exact hbound k
    _ = _ := by simp; ring

theorem excessBoxPairs_class_error {X A B K : ℕ} (one : Bool) (hK : 0<K) (hAB : A≤B)
    (m a : ℕ) (hm : 0<m) (ha : a<m) (hc : a.Coprime m) :
    |∑ z ∈ excessBoxPairs X A B K one, boxClassTest m a (groupedProduct z)| ≤
      3*((((A-(A-(B/K+1)):ℕ):ℝ)/m.totient+1) + (((B+B/K-B:ℕ):ℝ)/m.totient+1)) := by
  classical
  let S := excessBoxPairs X A B K one
  let L := Ioc (A-(B/K+1)) A
  let R := Ioc B (B+B/K)
  let w (n : ℕ) := (S.filter fun z => groupedProduct z=n).card
  let f (z : ℕ×ℕ) := boxClassTest m a (groupedProduct z)
  have hmap : (S : Set (ℕ×ℕ)).MapsTo groupedProduct (L ∪ R : Finset ℕ) := fun z hz =>
    excessBoxPairs_image one hK (mem_image_of_mem groupedProduct hz)
  have hh : (∑ z ∈ S, f z) = ∑ n ∈ L ∪ R, (w n:ℝ)*boxClassTest m a n := by
    rw [←sum_fiberwise_of_maps_to hmap f]
    apply sum_congr rfl
    intro n _
    calc
      _ = ∑ _z ∈ S.filter (fun z => groupedProduct z=n), boxClassTest m a n :=
        sum_congr rfl fun z hz => congrArg (boxClassTest m a) (mem_filter.mp hz).2
      _ = _ := by simp [w]
  have hdis : Disjoint L R := disjoint_left.mpr fun n hl hr =>
    (mem_Ioc.mp hr).1.not_ge ((mem_Ioc.mp hl).2.trans hAB)
  have hlim (n : ℕ) : w n≤3 := excessBoxPairs_multiplicity one n
  have hlb := strip_layers (Nat.sub_le A (B/K+1)) hm ha hc w hlim
  have hrb := strip_layers (Nat.le_add_right B (B/K)) hm ha hc w hlim
  change |∑ z ∈ S, f z| ≤ _
  rw [hh,sum_union hdis]
  exact (abs_add_le _ _).trans ((add_le_add hlb hrb).trans_eq (by ring))

/-- Uniform aggregate cost of the box residual at all moduli up to D. Only
the endpoint strips and the maximum fiber multiplicity enter this estimate. -/
theorem excessBoxPairs_total {X A B K D : ℕ} (one : Bool) (hK : 0<K) (hAB : A≤B)
    (a : ℕ → ℕ) (ha : ∀ m ∈ Icc 1 D, a m<m ∧ (a m).Coprime m) :
    (∑ m ∈ Icc 1 D, |∑ z ∈ excessBoxPairs X A B K one, boxClassTest m (a m) (groupedProduct z)|) ≤
      3*(((2*(B/K)+1 : ℕ):ℝ)*(harmonic D:ℝ)^2+2*D) := by
  have hl := endpoint_total (A-(B/K+1)) A D
  have hr := endpoint_total B (B+B/K) D
  calc
    _ ≤ ∑ m ∈ Icc 1 D, 3*((((A-(A-(B/K+1)):ℕ):ℝ)/m.totient+1) +
        (((B+B/K-B:ℕ):ℝ)/m.totient+1)) :=
      sum_le_sum fun m hm => excessBoxPairs_class_error one hK hAB m (a m)
        (mem_Icc.mp hm).1 (ha m hm).1 (ha m hm).2
    _ = _ := by rw [←mul_sum,sum_add_distrib]
    _ ≤ 3*((((A-(A-(B/K+1)):ℕ):ℝ)*(harmonic D:ℝ)^2+D)+
        (((B+B/K-B:ℕ):ℝ)*(harmonic D:ℝ)^2+D)) :=
      mul_le_mul_of_nonneg_left (add_le_add hl hr) (by norm_num)
    _ ≤ _ := by
      have hs : A-(A-(B/K+1))+(B+B/K-B) ≤ 2*(B/K)+1 := by omega
      have he := mul_le_mul_of_nonneg_right (show
        ((A-(A-(B/K+1)):ℕ):ℝ)+((B+B/K-B:ℕ):ℝ) ≤ ((2*(B/K)+1:ℕ):ℝ) by exact_mod_cast hs)
          (sq_nonneg (harmonic D:ℝ))
      linarith only [he]

/-- The singleton coefficient support in the character sum for one rectangle. -/
noncomputable def boxSingletonSet (X A B K : ℕ) (one : Bool) (i : ℕ×ℕ) : Finset ℕ :=
  (Icc 1 B).filter fun s => boxSingleton X one s ∧ s%2=1 ∧
    K*A<s*((K+i.2+1)*2^i.1) ∧ s*((K+i.2)*2^i.1)≤K*B

noncomputable def boxCofactorSet (X B K : ℕ) (i : ℕ×ℕ) : Finset ℕ :=
  (Icc 1 B).filter fun m => groupedHighPair X m ∧ m%2=1 ∧ windowBoxKey K m=i

/-- Recover the ordered prime pair support expected by the bilinear character estimate. -/
noncomputable def boxHighPrimePairs (X B K : ℕ) (i : ℕ×ℕ) : Finset (ℕ×ℕ) :=
  ((Icc 1 B) ×ˢ (Icc 1 B)).filter fun z =>
    z.1.Prime ∧ z.2.Prime ∧ z.1<z.2 ∧ groupedProduct z ∈ boxCofactorSet X B K i

theorem boxHighPrimePairs_image (X B K : ℕ) (i : ℕ×ℕ) :
    (boxHighPrimePairs X B K i).image groupedProduct = boxCofactorSet X B K i := by
  classical
  ext m
  constructor
  · intro hm
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp hz).2.2.2.2
  · intro hm
    obtain ⟨hi,⟨t,u,ht,hu,htu,_,_,he⟩,_⟩ := mem_filter.mp hm
    have hhi := (mem_Icc.mp hi).2
    have hprod := he.le.trans hhi
    refine mem_image.mpr ⟨(t,u),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨ht.pos,(Nat.le_mul_of_pos_right t hu.pos).trans hprod⟩,
       mem_Icc.mpr ⟨hu.pos,(Nat.le_mul_of_pos_left u ht.pos).trans hprod⟩⟩,
       ht,hu,htu,by change t*u ∈ boxCofactorSet X B K i; rw [he]; exact hm⟩,he⟩

theorem groupedWindowBox_character {q X A B K : ℕ} (one : Bool) (i : ℕ×ℕ)
    (χ : DirichletCharacter ℂ q) :
    (∑ z ∈ groupedWindowBox X A B K one i, χ (groupedProduct z : ℕ)) =
      SGTriplePrimitive.boxSum (boxHighPrimePairs X B K i) (boxSingletonSet X A B K one i) χ := by
  classical
  let T := boxSingletonSet X A B K one i
  let M := boxCofactorSet X B K i
  let P := boxHighPrimePairs X B K i
  have hinj : Set.InjOn groupedProduct (P : Set (ℕ×ℕ)) := by
    apply SGTriplePrimitive.pair_product_injective
    intro z hz
    obtain ⟨_,ht,hu,htu,_⟩ := mem_filter.mp hz
    exact ⟨ht,hu,htu⟩
  change (∑ z ∈ T ×ˢ M, χ (groupedProduct z : ℕ)) = _
  rw [sum_product,sum_comm]
  change (∑ m ∈ M, ∑ s ∈ T, χ (s*m : ℕ)) = ∑ p ∈ P, ∑ s ∈ T, χ (p.1*p.2*s : ℕ)
  have he : P.image groupedProduct=M := boxHighPrimePairs_image X B K i
  rw [←he,sum_image hinj]
  exact sum_congr rfl fun p _ => sum_congr rfl fun s _ =>
    congrArg (fun n : ℕ => χ n) (Nat.mul_comm s (p.1*p.2))

/-- The exact character-weighted version is available independently of the
class-first residual estimate used when summing errors over moduli. -/
theorem grouped_character_partition {q X K : ℕ} (v : Window X) (one : Bool) (hK : 0<K)
    (χ : DirichletCharacter ℂ q) :
    let A := 2*v.lo+1; let B := 2*v.hi+1
    (∑ n ∈ oddProductWindow A B, ((groupedSingletons X n one).card:ℂ)*χ n) =
      (∑ i ∈ windowBoxIndices B K,
        SGTriplePrimitive.boxSum (boxHighPrimePairs X B K i) (boxSingletonSet X A B K one i) χ) -
      ∑ z ∈ excessBoxPairs X A B K one, χ (groupedProduct z : ℕ) := by
  intro A B
  apply eq_sub_of_add_eq
  have hp := groupedBox_partition v one hK (fun n : ℕ => χ n)
  exact hp.symm.trans (sum_congr rfl fun i _ => groupedWindowBox_character one i χ)

end SGTripleDistribution

#print axioms SGTripleDistribution.excessBoxPairs_multiplicity
#print axioms SGTripleDistribution.excessBoxPairs_image
#print axioms SGTripleDistribution.groupedBox_partition
#print axioms SGTripleDistribution.excessBoxPairs_class_error
#print axioms SGTripleDistribution.excessBoxPairs_total
#print axioms SGTripleDistribution.boxHighPrimePairs_image
#print axioms SGTripleDistribution.groupedWindowBox_character
#print axioms SGTripleDistribution.grouped_character_partition

namespace SGTripleRectClasses

open Finset SGTriplePrimitive SGTripleImprimitive Chen.BombieriVinogradov
open scoped Classical

/-- Ambient characters evaluated on the product represented by each row.
Distinct rows can represent the same product and retain their multiplicities. -/
noncomputable def rowTwist {α : Type*} {q : ℕ} (S : Finset α) (n : α → ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ := ∑ x ∈ S, χ (n x)

noncomputable def classError {α : Type*} (S : Finset α) (n : α → ℕ) (q a : ℕ) : ℝ :=
  |(((S.filter fun x => n x ≡ a [MOD q]).card:ℝ) -
    ((S.filter fun x => (n x).Coprime q).card:ℝ) / q.totient)|

private theorem class_average {α : Type*} (S : Finset α) (n : α → ℕ) {q a : ℕ}
    (hq : 0<q) (ha : a.Coprime q) :
    (((S.filter fun x => n x ≡ a [MOD q]).card:ℂ)) =
      (∑ χ : DirichletCharacter ℂ q, χ (a:ZMod q)⁻¹ * rowTwist S n χ)/(q.totient:ℂ) := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  calc
    _ = ∑ x ∈ S, if n x ≡ a [MOD q] then (1:ℂ) else 0 := by rw [← sum_filter]; simp
    _ = ∑ x ∈ S, (∑ χ : DirichletCharacter ℂ q, χ (a:ZMod q)⁻¹ * χ (n x))/(q.totient:ℂ) := by
      apply sum_congr rfl
      intro x _
      rw [← Chen.residueIndicator_eq_character_average (d:=q) (x:=a) (m:=n x) hq ha]
      by_cases h : n x ≡ a [MOD q]
      · rw [if_pos h,if_pos h.symm]; norm_num
      · rw [if_neg h,if_neg fun hh => h hh.symm]; norm_num
    _ = _ := by simp_rw [rowTwist,mul_sum]; rw [← sum_div,sum_comm]

/-- The centered reduced-residue error only involves nonprincipal characters of q. -/
theorem classError_le_nonprincipal {α : Type*} (S : Finset α) (n : α → ℕ) {q a : ℕ}
    (hq : 0<q) (ha : a.Coprime q) :
    classError S n q a ≤
      (∑ χ : DirichletCharacter ℂ q, if χ=1 then 0 else ‖rowTwist S n χ‖)/(q.totient:ℝ) := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  let f (χ : DirichletCharacter ℂ q) := χ (a:ZMod q)⁻¹ * rowTwist S n χ
  have hau : IsUnit ((a:ZMod q)⁻¹) := by
    have hu : IsUnit ((a:ℤ):ZMod q) := by simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime a q).2 ha
    simpa only [Int.cast_natCast] using ZMod.isUnit_inv hu
  have hprincipal : f 1 = ((S.filter fun x => (n x).Coprime q).card:ℂ) := by
    simp only [f,MulChar.one_apply hau,one_mul,rowTwist]
    calc
      _ = ∑ x ∈ S, if (n x).Coprime q then (1:ℂ) else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases h : (n x).Coprime q
        · rw [if_pos h,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).2 h)]
        · rw [if_neg h,MulChar.map_nonunit _ (fun hh => h ((ZMod.isUnit_iff_coprime _ _).1 hh))]
      _ = _ := by rw [← sum_filter]; simp
  have hmask : (∑ χ, f χ) - f 1 = ∑ χ, if χ=1 then 0 else f χ := by
    rw [← Fintype.sum_ite_eq' (1 : DirichletCharacter ℂ q) (fun _ => f 1),← sum_sub_distrib]
    apply sum_congr rfl
    intro χ _
    by_cases h : χ=1 <;> simp [h]
  have hsplit : (((S.filter fun x => n x ≡ a [MOD q]).card:ℂ)) -
      ((S.filter fun x => (n x).Coprime q).card:ℂ)/(q.totient:ℂ) =
      (∑ χ, if χ=1 then 0 else f χ)/(q.totient:ℂ) := by
    rw [class_average S n hq ha,← hprincipal,← sub_div,← hmask]
  unfold classError
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_div]
  push_cast
  rw [hsplit,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro χ _
  by_cases h : χ=1
  · simp [h]
  · simp only [h,if_false,f,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)

abbrev pairProduct (p : (ℕ × ℕ) × ℕ) : ℕ := p.1.1*p.1.2*p.2

theorem rowTwist_box {q : ℕ} (P : Finset (ℕ × ℕ)) (T : Finset ℕ)
    (χ : DirichletCharacter ℂ q) : rowTwist (P ×ˢ T) pairProduct χ = boxSum P T χ := by
  simp only [rowTwist,sum_product,boxSum,pairProduct]

noncomputable def lifted {q : ℕ} (s : Source q) : DirichletCharacter ℂ q :=
  DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors s.1.2) s.2.1

/-- The selected primitive source conductors for one *ambient* modulus, with
the actual ambient totient as weight. -/
noncomputable def sourceMean {α : Type*} (S : Finset α) (n : α → ℕ)
    (q : ℕ) (p : ℕ → Prop) : ℝ :=
  ∑ s : Source q, if p s.1.1 ∧ s.2.1 ≠ 1 then ‖rowTwist S n (lifted s)‖/(q.totient:ℝ) else 0

/-- Split the actual mod-q average at K, preserving its small-conductor term
on the original rows. This applies in particular to raw pools and factor boxes. -/
theorem classError_split {α : Type*} (S : Finset α) (n : α → ℕ) {q a : ℕ}
    (K : ℕ) (hq : 0<q) (ha : a.Coprime q) :
    classError S n q a ≤ sourceMean S n q (·≤K) + sourceMean S n q (K<·) := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  refine (classError_le_nonprincipal S n hq ha).trans_eq ?_
  rw [sum_div]
  let f (χ : DirichletCharacter ℂ q) := (if χ=1 then 0 else ‖rowTwist S n χ‖)/(q.totient:ℝ)
  trans ∑ s : Source q, f ((Chen.primitiveLiftEquiv q) s)
  · refine Eq.trans ?_ ((Chen.primitiveLiftEquiv q).sum_comp f).symm
    apply sum_congr (Finset.ext fun _ => by simp)
    intro χ _
    by_cases h : χ=1 <;> simp [h,f]
  rw [sourceMean,sourceMean,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  change (if Chen.primitiveLift q s=1 then 0 else ‖rowTwist S n (lifted s)‖)/_ = _
  by_cases hc : s.2.1=1
  · simp [hc,(primitiveLift_eq_one_iff q s).2 hc]
  · have hχ : Chen.primitiveLift q s ≠ 1 := fun hh => hc ((primitiveLift_eq_one_iff q s).1 hh)
    by_cases hd : s.1.1≤K <;> simp [hc,hχ,hd]

private abbrev ambientIndex := Σ q : ℕ, Source q
private abbrev blockIndex := ℕ × (Σ d : ℕ, DirichletCharacter ℂ d)
private def coordinates (i : ambientIndex) : blockIndex := (i.1/i.2.1.1,⟨i.2.1.1,i.2.2.1⟩)

private theorem coordinates_injective : Function.Injective coordinates := by
  rintro ⟨q,⟨⟨d,hd⟩,⟨χ,hχ⟩⟩⟩ ⟨q',⟨⟨d',hd'⟩,⟨χ',hχ'⟩⟩⟩ he
  change ((q/d,⟨d,χ⟩) : blockIndex) = (q'/d',⟨d',χ'⟩) at he
  obtain ⟨hm,hψ⟩ := Prod.mk.inj he
  cases hψ
  have heq : q=q' := calc
    q = d*(q/d) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
    _ = d*(q'/d) := by rw [hm]
    _ = q' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd')
  subst q'
  rfl

private noncomputable def blockTerm (P : Finset (ℕ × ℕ)) (T : Finset ℕ) (z : blockIndex) : ℝ :=
  if z.2.2.IsPrimitive then ((z.2.1*z.1).totient:ℝ)⁻¹ *
    ‖boxSum P T (DirichletCharacter.changeLevel (dvd_mul_right z.2.1 z.1) z.2.2)‖ else 0

/-- Reindex the actual ambient moduli q≤R in one conductor band by (q/d,d,χ).
Dropping d*(q/d)≤R adds only nonnegative terms. -/
theorem ambient_band_le_lifted (P : Finset (ℕ × ℕ)) (T : Finset ℕ) (D R : ℕ) :
    (∑ q ∈ Icc 1 R, sourceMean (P ×ˢ T) pairProduct q (fun d => D<d ∧ d≤2*D)) ≤
      ∑ m ∈ Icc 1 R, liftedBoxMean D m P T := by
  classical
  let fibers (q : ℕ) :=
    (univ : Finset (Source q)).filter fun s => (D<s.1.1 ∧ s.1.1≤2*D) ∧ s.2.1 ≠ 1
  let A : Finset ambientIndex := (Icc 1 R).sigma fibers
  let B := Icc 1 R ×ˢ characterIndicesIoc D (2*D)
  have hsub : A.image coordinates ⊆ B := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hq,hs⟩ := mem_sigma.mp hi
    obtain ⟨hb,_⟩ := (mem_filter.mp hs).2
    have hd := Nat.dvd_of_mem_divisors i.2.1.2
    have hq' := mem_Icc.mp hq
    have hdq := Nat.le_of_dvd hq'.1 hd
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos hdq (Nat.pos_of_mem_divisors i.2.1.2),
      (Nat.div_le_self _ _).trans hq'.2⟩,mem_sigma.mpr ⟨mem_Ioc.mpr hb,mem_univ _⟩⟩
  calc
    _ = ∑ i ∈ A, ‖rowTwist (P ×ˢ T) pairProduct (lifted i.2)‖/(i.1.totient:ℝ) := by
      refine Eq.trans ?_ (Finset.sum_sigma (Icc 1 R) fibers
        (fun i : ambientIndex => ‖rowTwist (P ×ˢ T) pairProduct (lifted i.2)‖/(i.1.totient:ℝ))).symm
      simp only [fibers,sum_filter,sourceMean]
      apply sum_congr rfl
      intro q _
      apply sum_congr (Finset.ext fun _ => by simp)
      intro s _
      by_cases h : (D<s.1.1 ∧ s.1.1≤2*D) ∧ s.2.1≠1 <;> simp [h]
    _ = ∑ z ∈ A.image coordinates, blockTerm P T z := by
      rw [sum_image coordinates_injective.injOn]
      apply sum_congr rfl
      rintro ⟨q,⟨⟨d,hd⟩,⟨χ,hχ⟩⟩⟩ _
      obtain ⟨m,rfl⟩ := Nat.dvd_of_mem_divisors hd
      have hd' := Nat.pos_of_mem_divisors hd
      have hco : coordinates ⟨d*m,⟨⟨d,hd⟩,⟨χ,hχ⟩⟩⟩ = (m,⟨d,χ⟩) := by
        exact Prod.ext (Nat.mul_div_cancel_left _ hd') rfl
      rw [hco]
      simp only [blockTerm,hχ,if_true,rowTwist_box,lifted,div_eq_mul_inv]
      exact mul_comm _ _
    _ ≤ ∑ z ∈ B, blockTerm P T z := sum_le_sum_of_subset_of_nonneg hsub
      (fun z _ _ => by unfold blockTerm; split <;> positivity)
    _ = _ := by simp only [B,sum_product,liftedBoxMean,blockTerm]

/-- An estimate for the actual sum over ambient moduli and induced
nonprincipal characters with primitive conductor in (D,2D]. -/
theorem ambient_band_geometry :
    ∃ C : ℝ, 0<C ∧ ∀ (R D M N K L : ℕ) (P : Finset (ℕ × ℕ)) (T : Finset ℕ) (X H : ℝ),
      1≤D → (∀ t ∈ P, t.1.Prime ∧ t.2.Prime ∧ t.1 < t.2) →
      P.image (fun t => t.1*t.2) ⊆ Ioc M (M+N) → T ⊆ Ioc K (K+L) →
      0<H → H≤D → 4*((D:ℝ)*H)^2≤X → 2*N*H^2≤X → 2*L*H^2≤X → (N:ℝ)*L≤X →
      (∑ q ∈ Icc 1 R, sourceMean (P ×ˢ T) pairProduct q (fun d => D<d ∧ d≤2*D)) ≤
        (harmonic R:ℝ)^2 * (2*C*X/H) := by
  obtain ⟨C,hC,h⟩ := lifted_boxes_le_of_geometry
  exact ⟨C,hC,fun R D M N K L P T X H hD hp hP hT hH hHD hd hn hl hnl =>
    (ambient_band_le_lifted P T D R).trans (h R D M N K L P T X H hD hp hP hT hH hHD hd hn hl hnl)⟩

private theorem sourceMean_adjacent {α : Type*} (S : Finset α) (n : α → ℕ) (q A B C : ℕ)
    (h₁ : A≤B) (h₂ : B≤C) :
    sourceMean S n q (fun d => A<d ∧ d≤C) =
      sourceMean S n q (fun d => A<d ∧ d≤B) + sourceMean S n q (fun d => B<d ∧ d≤C) := by
  classical
  simp only [sourceMean,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  by_cases h : s.2.1=1
  · simp [h]
  · by_cases ha : A<s.1.1 <;> by_cases hb : s.1.1≤B <;> by_cases hc : s.1.1≤C <;>
      simp_all <;> omega

private theorem sourceMean_blocks {α : Type*} (S : Finset α) (n : α → ℕ) (q F J : ℕ) :
    sourceMean S n q (fun d => F<d ∧ d≤F*2^J) =
      ∑ j ∈ range J, sourceMean S n q (fun d => F*2^j<d ∧ d≤2*(F*2^j)) := by
  induction J with
  | zero =>
      simp only [pow_zero,mul_one,range_zero,sum_empty,sourceMean]
      exact sum_eq_zero fun s _ => if_neg (fun h => h.1.1.not_ge h.1.2)
  | succ j ih =>
      rw [sum_range_succ,← ih,show F*2^(j+1)=2*(F*2^j) by ring]
      apply sourceMean_adjacent
      · exact Nat.le_mul_of_pos_right F (pow_pos (by decide) j)
      · omega

/-- Any ambient modulus q≤F*2^J uses exactly these J disjoint conductor
blocks above F, including sources with conductor equal to a dyadic endpoint. -/
theorem sourceMean_large_blocks {α : Type*} (S : Finset α) (n : α → ℕ) (q F J : ℕ)
    (hq : q≤F*2^J) :
    sourceMean S n q (F<·) = ∑ j ∈ range J,
      sourceMean S n q (fun d => F*2^j<d ∧ d≤2*(F*2^j)) := by
  rw [← sourceMean_blocks]
  unfold sourceMean
  apply sum_congr rfl
  intro s _
  have h := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp s.1.2).2)
    (Nat.dvd_of_mem_divisors s.1.2)).trans hq
  simp [h]

/-- Summed reduced-class discrepancy of a genuine rectangular triple array.
One may select a different reduced residue for every ambient modulus. The only
unestimated twists in this formula have primitive conductor at most F. -/
theorem classError_box_geometry :
    ∃ C : ℝ, 0<C ∧ ∀ (R F J M N K L : ℕ) (P : Finset (ℕ × ℕ)) (T : Finset ℕ)
      (a : ℕ → ℕ) (X H : ℝ),
      1≤F → R≤F*2^J → (∀ q ∈ Icc 1 R, (a q).Coprime q) →
      (∀ t ∈ P, t.1.Prime ∧ t.2.Prime ∧ t.1 < t.2) →
      P.image (fun t => t.1*t.2) ⊆ Ioc M (M+N) → T ⊆ Ioc K (K+L) →
      0<H → H≤F → (∀ j < J, 4*(((F*2^j:ℕ):ℝ)*H)^2≤X) →
      2*N*H^2≤X → 2*L*H^2≤X → (N:ℝ)*L≤X →
      (∑ q ∈ Icc 1 R, classError (P ×ˢ T) pairProduct q (a q)) ≤
        (∑ q ∈ Icc 1 R, sourceMean (P ×ˢ T) pairProduct q (·≤F)) +
          J * ((harmonic R:ℝ)^2 * (2*C*X/H)) := by
  classical
  obtain ⟨C,hC,h⟩ := ambient_band_geometry
  refine ⟨C,hC,?_⟩
  intro R F J M N K L P T a X H hF hR hres hp hP hT hH hHF hd hn hl hnl
  calc
    _ ≤ ∑ q ∈ Icc 1 R, (sourceMean (P ×ˢ T) pairProduct q (·≤F) +
        ∑ j ∈ range J, sourceMean (P ×ˢ T) pairProduct q (fun d => F*2^j<d ∧ d≤2*(F*2^j))) := by
      apply sum_le_sum
      intro q hq
      rw [← sourceMean_large_blocks _ _ q F J ((mem_Icc.mp hq).2.trans hR)]
      exact classError_split _ _ F (mem_Icc.mp hq).1 (hres q hq)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_comm (s:=Icc 1 R) (t:=range J)]
      apply add_le_add le_rfl
      calc
        _ ≤ ∑ _j ∈ range J, ((harmonic R:ℝ)^2 * (2*C*X/H)) := by
          apply sum_le_sum
          intro j hj
          have hfj : F≤F*2^j := Nat.le_mul_of_pos_right F (pow_pos (by decide) j)
          exact h R (F*2^j) M N K L P T X H (hF.trans hfj) hp hP hT hH
            (hHF.trans (by exact_mod_cast hfj)) (hd j (mem_range.mp hj)) hn hl hnl
        _ = _ := by simp

private theorem pair_representatives {U : Finset ℕ} {x : ℕ}
    (hU : ∀ m ∈ U, SGTripleDistribution.groupedHighPair x m) :
    ∃ P : Finset (ℕ×ℕ), (∀ p ∈ P, p.1.Prime ∧ p.2.Prime ∧ p.1<p.2) ∧
      P.image (fun p => p.1*p.2) = U := by
  classical
  let G (m : ℕ) (p : ℕ×ℕ) := p.1.Prime ∧ p.2.Prime ∧ p.1<p.2 ∧ p.1*p.2=m
  let f (m : ℕ) : ℕ×ℕ := if h : ∃ p, G m p then h.choose else (0,0)
  have h (m : ℕ) (hm : m∈U) : G m (f m) := by
    obtain ⟨t,u,ht,hu,htu,_,_,he⟩ := hU m hm
    have hh : ∃ p, G m p := ⟨(t,u),ht,hu,htu,he⟩
    simpa only [f,dif_pos hh] using hh.choose_spec
  refine ⟨U.image f,?_,?_⟩
  · intro p hp
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
    exact ⟨(h m hm).1,(h m hm).2.1,(h m hm).2.2.1⟩
  · ext m
    constructor
    · intro hm
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
      rwa [(h z hz).2.2.2]
    · intro hm
      exact mem_image.mpr ⟨f m,mem_image_of_mem f hm,(h m hm).2.2.2⟩

abbrev coordinateProduct (z : ℕ×ℕ) := z.1*z.2

private theorem rowSum_products {β : Type*} [AddCommMonoid β] (P : Finset (ℕ×ℕ)) (T : Finset ℕ)
    (hp : ∀ p ∈ P, p.1.Prime ∧ p.2.Prime ∧ p.1<p.2) (f : ℕ → β) :
    (∑ z ∈ T ×ˢ P.image (fun p => p.1*p.2), f (coordinateProduct z)) =
      ∑ z ∈ P ×ˢ T, f (pairProduct z) := by
  rw [sum_product,sum_product]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_image (pair_product_injective P hp)]
  exact sum_congr rfl fun p _ => congrArg f (mul_comm t (p.1*p.2))

private theorem classes_products (P : Finset (ℕ×ℕ)) (T : Finset ℕ)
    (hp : ∀ p ∈ P, p.1.Prime ∧ p.2.Prime ∧ p.1<p.2) (q a : ℕ) :
    classError (T ×ˢ P.image (fun p => p.1*p.2)) coordinateProduct q a =
      classError (P ×ˢ T) pairProduct q a := by
  classical
  have hc (p : ℕ → Prop) [DecidablePred p] :
      ((T ×ˢ P.image (fun t => t.1*t.2)).filter fun z => p (coordinateProduct z)).card =
      ((P ×ˢ T).filter fun z => p (pairProduct z)).card := by
    have h := rowSum_products P T hp (fun n => if p n then (1:ℕ) else 0)
    simpa [← sum_filter] using h
  unfold classError
  rw [hc (fun n => n ≡ a [MOD q]),hc (fun n => n.Coprime q)]

private theorem source_products (P : Finset (ℕ×ℕ)) (T : Finset ℕ)
    (hp : ∀ p ∈ P, p.1.Prime ∧ p.2.Prime ∧ p.1<p.2) (q : ℕ) (c : ℕ → Prop) :
    sourceMean (T ×ˢ P.image (fun p => p.1*p.2)) coordinateProduct q c =
      sourceMean (P ×ˢ T) pairProduct q c := by
  classical
  apply sum_congr rfl
  intro s _
  by_cases h : c s.1.1 ∧ s.2.1≠1
  · simp only [h,rowTwist]
    rw [rowSum_products P T hp (fun n : ℕ => lifted s n)]
  · simp only [h,if_false]

/-- The ambient discrepancy bound in the integer coordinates used by the
window boxes: singleton s in V and distinct-prime semiprime m in U. -/
theorem grouped_rectangle_geometry :
    ∃ C : ℝ, 0<C ∧ ∀ (x R F J M N K L : ℕ) (V U : Finset ℕ)
      (a : ℕ → ℕ) (X H : ℝ),
      1≤F → R≤F*2^J → (∀ q ∈ Icc 1 R, (a q).Coprime q) →
      (∀ m ∈ U, SGTripleDistribution.groupedHighPair x m) →
      U ⊆ Ioc M (M+N) → V ⊆ Ioc K (K+L) →
      0<H → H≤F → (∀ j < J, 4*(((F*2^j:ℕ):ℝ)*H)^2≤X) →
      2*N*H^2≤X → 2*L*H^2≤X → (N:ℝ)*L≤X →
      (∑ q ∈ Icc 1 R, classError (V ×ˢ U) coordinateProduct q (a q)) ≤
        (∑ q ∈ Icc 1 R, sourceMean (V ×ˢ U) coordinateProduct q (·≤F)) +
          J * ((harmonic R:ℝ)^2 * (2*C*X/H)) := by
  obtain ⟨C,hC,h⟩ := classError_box_geometry
  refine ⟨C,hC,?_⟩
  intro x R F J M N K L V U a X H hF hR hres hU hM hK hH hHF hd hn hl hnl
  obtain ⟨P,hp,rfl⟩ := pair_representatives hU
  simp_rw [classes_products P V hp,source_products P V hp]
  exact h R F J M N K L P V a X H hF hR hres hp hM hK hH hHF hd hn hl hnl

end SGTripleRectClasses

#print axioms SGTripleRectClasses.classError_le_nonprincipal
#print axioms SGTripleRectClasses.classError_split
#print axioms SGTripleRectClasses.ambient_band_le_lifted
#print axioms SGTripleRectClasses.ambient_band_geometry
#print axioms SGTripleRectClasses.sourceMean_large_blocks
#print axioms SGTripleRectClasses.classError_box_geometry
#print axioms SGTripleRectClasses.grouped_rectangle_geometry

namespace SGTripleRectGeometry

open Finset Real SophieGermain SGTripleDistribution SGTripleRectClasses
open scoped Classical

private theorem high_to_rough {x r : ℕ} (hr : 0<r) (h : (cap x)^5≤r^16) :
    (cap x)^19≤r^200 := calc
  _ ≤ (cap x)^(5*4) := Nat.pow_le_pow_right (by unfold cap; omega) (by decide)
  _ = ((cap x)^5)^4 := pow_mul _ _ _
  _ ≤ (r^16)^4 := Nat.pow_le_pow_left h 4
  _ = r^(16*4) := (pow_mul _ _ _).symm
  _ ≤ _ := Nat.pow_le_pow_right hr (by decide)

private theorem rough_lower {x r : ℕ} (h : (cap x)^19≤r^200) :
    (cap x:ℝ)^(19/200:ℝ) ≤ r := by
  apply (rpow_le_rpow_iff (rpow_nonneg (by positivity) _) (Nat.cast_nonneg r) (by norm_num : (0:ℝ)<200)).mp
  rw [← rpow_mul (by positivity),show (19/200:ℝ)*200=19 by norm_num]
  exact_mod_cast h

/-- All singleton coordinates, and the grouped semiprime coordinates, are
bounded below by the original roughness threshold. -/
theorem support_lower {x A B K : ℕ} {one : Bool} {i : ℕ×ℕ} :
    (∀ s ∈ boxSingletonSet x A B K one i, (cap x:ℝ)^(19/200:ℝ)≤s) ∧
    (∀ m ∈ boxCofactorSet x B K i, (cap x:ℝ)^(19/200:ℝ)≤m) := by
  classical
  constructor
  · intro s hs
    obtain ⟨_,⟨hsp,hband⟩,_⟩ := mem_filter.mp hs
    apply rough_lower
    cases one
    · exact high_to_rough hsp.pos hband
    · exact hband.1
  · intro m hm
    obtain ⟨_,⟨t,u,ht,hu,_,htc,_,rfl⟩,_⟩ := mem_filter.mp hm
    exact (rough_lower (high_to_rough ht.pos htc)).trans
      (by exact_mod_cast Nat.le_mul_of_pos_right t hu.pos)

private theorem singleton_between_primes {x A B K r s t : ℕ} {one : Bool} {i : ℕ×ℕ}
    (hr : r ∈ boxSingletonSet x A B K one i) (ht : t ∈ boxSingletonSet x A B K one i)
    (hrs : r≤s) (hst : s≤t) (hsp : s.Prime) : s ∈ boxSingletonSet x A B K one i := by
  classical
  obtain ⟨hrI,⟨hrp,hrb⟩,hodd,hrlo,_⟩ := mem_filter.mp hr
  obtain ⟨htI,⟨_,htb⟩,_,_,hthi⟩ := mem_filter.mp ht
  have hr₂ := hrp.two_le
  have hsodd : s%2=1 := hsp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hrI).1.trans hrs,hst.trans (mem_Icc.mp htI).2⟩,
    ⟨hsp,?_⟩,hsodd,hrlo.trans_le (Nat.mul_le_mul_right _ hrs),(Nat.mul_le_mul_right _ hst).trans hthi⟩
  cases one
  · exact hrb.trans (Nat.pow_le_pow_left hrs 16)
  · exact ⟨hrb.1.trans (Nat.pow_le_pow_left hrs 200),(Nat.pow_le_pow_left hst 16).trans_lt htb.2⟩

/-- The nonempty singleton side is exactly one ordinary prime interval. In
particular both exact support geometry and the rough lower bound for the
upper endpoint are available when applying the prime-character estimate. -/
theorem singleton_prime_interval {x A B K : ℕ} (one : Bool) (i : ℕ×ℕ)
    (hV : (boxSingletonSet x A B K one i).Nonempty) :
    ∃ lo Y : ℕ, boxSingletonSet x A B K one i = (Ioc lo Y).filter Nat.Prime ∧
      lo≤Y ∧ (cap x:ℝ)^(19/200:ℝ)≤Y ∧ Y≤B ∧ Y ∈ boxSingletonSet x A B K one i := by
  classical
  let V := boxSingletonSet x A B K one i
  let r := V.min' hV
  let Y := V.max' hV
  have hr : r ∈ V := min'_mem V hV
  have hY : Y ∈ V := max'_mem V hV
  have hr0 : 0<r := (mem_Icc.mp (mem_filter.mp hr).1).1
  have hrY : r≤Y := V.le_max' r hr
  refine ⟨r-1,Y,?_,by omega,(support_lower (one:=one)).1 Y hY,(mem_Icc.mp (mem_filter.mp hY).1).2,hY⟩
  ext s
  constructor
  · intro hs
    have h₁ := V.min'_le _ hs
    have h₂ := V.le_max' _ hs
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by change r≤s at h₁; omega,h₂⟩,(mem_filter.mp hs).2.1.1⟩
  · intro hs
    obtain ⟨hh,hsp⟩ := mem_filter.mp hs
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hh
    exact singleton_between_primes hr hY (by omega) hu hsp

private theorem corner {x A B K : ℕ} {one : Bool} {i : ℕ×ℕ} {s m : ℕ}
    (hAB : A≤B) (hK : 0<K) (hs : s ∈ boxSingletonSet x A B K one i)
    (hm : m ∈ boxCofactorSet x B K i) : s*m≤2*B := by
  by_cases hb : s*m≤B
  · omega
  · have hpair : (s,m) ∈ groupedWindowBox x A B K one i := mem_product.mpr ⟨hs,hm⟩
    have him : s*m ∈ (({i} : Finset (ℕ×ℕ)).biUnion (groupedWindowBox x A B K one)).image (fun z => z.1*z.2) := by
      rw [singleton_biUnion]
      exact mem_image_of_mem _ hpair
    have he := groupedWindowBox_excess one ({i} : Finset (ℕ×ℕ)) hK (mem_sdiff.mpr
      ⟨him,fun h => hb (mem_Ioc.mp h).2⟩)
    have hd := Nat.div_le_self B K
    simp only [mem_union,mem_Ioc] at he
    omega

/-- The occupied box satisfies the size hypothesis for the small-conductor
estimate: the number of grouped prime pairs times the singleton endpoint is
at most twice the upper product endpoint. -/
theorem singleton_interval_pair_mass {x A B K : ℕ} (one : Bool) (i : ℕ×ℕ)
    (hAB : A≤B) (hK : 0<K) (hV : (boxSingletonSet x A B K one i).Nonempty)
    (hU : (boxCofactorSet x B K i).Nonempty) :
    ∃ lo Y : ℕ, boxSingletonSet x A B K one i = (Ioc lo Y).filter Nat.Prime ∧
      lo≤Y ∧ (cap x:ℝ)^(19/200:ℝ)≤Y ∧ Y≤B ∧ (boxHighPrimePairs x B K i).card*Y≤2*B := by
  classical
  obtain ⟨lo,Y,he,hlo,hY,hB,hm⟩ := singleton_prime_interval one i hV
  let U := boxCofactorSet x B K i
  let N := U.max' hU
  have hN : N∈U := max'_mem U hU
  have huc : U.card ≤ N := by
    calc
      _ ≤ (Ioc 0 N).card := card_le_card (fun z hz => mem_Ioc.mpr
        ⟨(mem_Icc.mp (mem_filter.mp hz).1).1,U.le_max' z hz⟩)
      _ = N := by simp
  have hp : ∀ p ∈ boxHighPrimePairs x B K i, p.1.Prime ∧ p.2.Prime ∧ p.1<p.2 := by
    intro p hp
    obtain ⟨_,h₁,h₂,h₃,_⟩ := mem_filter.mp hp
    exact ⟨h₁,h₂,h₃⟩
  have hic := congrArg Finset.card (boxHighPrimePairs_image x B K i)
  unfold groupedProduct at hic
  rw [card_image_of_injOn (SGTriplePrimitive.pair_product_injective _ hp)] at hic
  exact ⟨lo,Y,he,hlo,hY,hB,by rw [hic,mul_comm]; exact
    (Nat.mul_le_mul_left Y huc).trans (corner hAB hK hm hN)⟩

/-- Taking both actual support maxima gives interval lengths with product at
most twice the upper window endpoint. Roughness bounds both individual lengths. -/
theorem occupied_geometry {x A B K : ℕ} (one : Bool) (i : ℕ×ℕ) (hAB : A≤B) (hK : 0<K)
    (hV : (boxSingletonSet x A B K one i).Nonempty) (hU : (boxCofactorSet x B K i).Nonempty) :
    ∃ N L : ℕ, boxCofactorSet x B K i ⊆ Ioc 0 N ∧ boxSingletonSet x A B K one i ⊆ Ioc 0 L ∧
      N*L≤2*B ∧ (cap x:ℝ)^(19/200:ℝ)≤N ∧ (cap x:ℝ)^(19/200:ℝ)≤L := by
  classical
  let U := boxCofactorSet x B K i
  let V := boxSingletonSet x A B K one i
  let N := U.max' hU
  let L := V.max' hV
  have hN : N∈U := max'_mem U hU
  have hL : L∈V := max'_mem V hV
  refine ⟨N,L,?_,?_,?_,(support_lower (A:=A) (one:=one)).2 N hN,(support_lower (one:=one)).1 L hL⟩
  · intro m hm
    exact mem_Ioc.mpr ⟨(mem_Icc.mp (mem_filter.mp hm).1).1,U.le_max' _ hm⟩
  · intro s hs
    exact mem_Ioc.mpr ⟨(mem_Icc.mp (mem_filter.mp hs).1).1,V.le_max' _ hs⟩
  · exact (Nat.mul_comm N L).le.trans (corner hAB hK hL hN)

/-- Discrepancy for one actual window box after checking its length and product
conditions from the box itself. Only the conductor cutoff conditions involve H. -/
theorem window_box_geometry :
    ∃ C : ℝ, 0<C ∧ ∀ (x R F J K : ℕ) (v : Window x) (one : Bool) (i : ℕ×ℕ)
      (a : ℕ → ℕ) (H : ℝ), 0<K → 1≤F → R≤F*2^J →
      (∀ q ∈ Icc 1 R, (a q).Coprime q) → 0<H → H≤F →
      2*H^2 ≤ (cap x:ℝ)^(19/200:ℝ) →
      (∀ j < J, 4*(((F*2^j:ℕ):ℝ)*H)^2≤2*(cap x)) →
      let S := groupedWindowBox x (2*v.lo+1) (2*v.hi+1) K one i
      (∑ q ∈ Icc 1 R, classError S coordinateProduct q (a q)) ≤
        (∑ q ∈ Icc 1 R, sourceMean S coordinateProduct q (·≤F)) +
          J * ((harmonic R:ℝ)^2 * (2*C*(2*(cap x))/H)) := by
  classical
  obtain ⟨C,hC,h⟩ := grouped_rectangle_geometry
  refine ⟨C,hC,?_⟩
  intro x R F J K v one i a H hK hF hR ha hH hHF hrough hd
  let A := 2*v.lo+1
  let B := 2*v.hi+1
  let U := boxCofactorSet x B K i
  let V := boxSingletonSet x A B K one i
  change (∑ q ∈ Icc 1 R, classError (V ×ˢ U) coordinateProduct q (a q)) ≤
        (∑ q ∈ Icc 1 R, sourceMean (V ×ˢ U) coordinateProduct q (·≤F)) + _
  by_cases hV : V.Nonempty
  · by_cases hU : U.Nonempty
    · have hAB : A≤B := by dsimp [A,B]; have := v.ordered; omega
      obtain ⟨N,L,hN,hL,hnl,hn,hl⟩ := occupied_geometry one i hAB hK hV hU
      have hb : B≤cap x := by dsimp [B]; unfold cap; have := v.right; omega
      have hprod : (N:ℝ)*L ≤ 2*(cap x) := by exact_mod_cast hnl.trans (Nat.mul_le_mul_left 2 hb)
      have hsideN : 2*(N:ℝ)*H^2 ≤ 2*(cap x) := by
        calc _ = (N:ℝ)*(2*H^2) := by ring
             _ ≤ (N:ℝ)*L := mul_le_mul_of_nonneg_left (hrough.trans hl) (Nat.cast_nonneg _)
             _ ≤ _ := hprod
      have hsideL : 2*(L:ℝ)*H^2 ≤ 2*(cap x) := by
        calc _ = (2*H^2)*(L:ℝ) := by ring
             _ ≤ (N:ℝ)*L := mul_le_mul_of_nonneg_right (hrough.trans hn) (Nat.cast_nonneg _)
             _ ≤ _ := hprod
      exact h x R F J 0 N 0 L V U a (2*(cap x)) H hF hR ha
        (fun _ hm => (mem_filter.mp hm).2.1) (by simpa using hN) (by simpa using hL)
        hH hHF hd hsideN hsideL hprod
    · rw [not_nonempty_iff_eq_empty.mp hU]
      simp [classError,sourceMean,rowTwist]
      positivity
  · rw [not_nonempty_iff_eq_empty.mp hV]
    simp [classError,sourceMean,rowTwist]
    positivity

end SGTripleRectGeometry

#print axioms SGTripleRectGeometry.support_lower
#print axioms SGTripleRectGeometry.singleton_prime_interval
#print axioms SGTripleRectGeometry.singleton_interval_pair_mass
#print axioms SGTripleRectGeometry.occupied_geometry
#print axioms SGTripleRectGeometry.window_box_geometry

namespace SGSmallBoxes

open Finset Filter Real SophieGermain SGTriplePrimitive SGTripleImprimitive
open scoped Topology

/-- Removing primes that divide the complementary modulus from a single
prime interval costs at most the number of distinct primes in that modulus. -/
theorem unit_prime_interval {m q L Y : ℕ} (hm : 0<m) (χ : DirichletCharacter ℂ q)
    (hLY : L≤Y) (B : ℝ) (hB : ∀ y≤Y, ‖∑ p ∈ Nat.primesLE y, χ p‖ ≤ B) :
    ‖∑ p ∈ unitThird m ((Ioc L Y).filter Nat.Prime), χ p‖ ≤ 2*B+m.primeFactors.card := by
  classical
  let T := (Ioc L Y).filter Nat.Prime
  have hsub : Nat.primesLE L ⊆ Nat.primesLE Y := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hLY,(Nat.mem_primesLE.mp hp).2⟩
  have he : Nat.primesLE Y \ Nat.primesLE L = T := by
    ext p
    simp only [Finset.mem_sdiff,Nat.mem_primesLE,T,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨hY,hp⟩,hn⟩
      exact ⟨⟨lt_of_not_ge (fun h => hn ⟨h,hp⟩),hY⟩,hp⟩
    · rintro ⟨⟨hl,hY⟩,hp⟩
      exact ⟨⟨hY,hp⟩,fun h => hl.not_ge h.1⟩
  have hsum := sum_sdiff hsub (f:=fun p : ℕ => χ p)
  rw [he] at hsum
  have hwhole : ‖∑ p ∈ T, χ p‖ ≤ 2*B := by
    rw [show (∑ p ∈ T, χ p) = (∑ p ∈ Nat.primesLE Y, χ p)-(∑ p ∈ Nat.primesLE L, χ p) by
      rw [← hsum]; abel]
    exact (norm_sub_le _ _).trans (by linarith only [hB Y le_rfl,hB L hLY])
  have hs : unitThird m T ⊆ T := filter_subset _ _
  have hbad : T \ unitThird m T ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hp
    have hpr := (mem_filter.mp ht).2
    have hnd : ¬p.Coprime m := fun hh => hn (mem_filter.mpr ⟨ht,hh⟩)
    exact Nat.mem_primeFactors.mpr ⟨hpr,Classical.byContradiction (fun hx => hnd (hpr.coprime_iff_not_dvd.mpr hx)),hm.ne'⟩
  have herr : ‖∑ p ∈ T \ unitThird m T, χ p‖ ≤ (m.primeFactors.card:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _p ∈ T \ unitThird m T, (1:ℝ) :=
        sum_le_sum fun p _ => DirichletCharacter.norm_le_one χ _
      _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul,mul_one] using
                    (show (((T \ unitThird m T).card):ℝ)≤m.primeFactors.card by exact_mod_cast card_le_card hbad)
  have hh := sum_sdiff hs (f:=fun p : ℕ => χ p)
  change ‖∑ p ∈ unitThird m T, χ p‖ ≤ _
  rw [show (∑ p ∈ unitThird m T, χ p) = (∑ p ∈ T, χ p)-(∑ p ∈ T \ unitThird m T, χ p) by
    rw [← hh]; abel]
  exact (norm_sub_le _ _).trans (add_le_add hwhole herr)

/-- A small primitive source can be lifted to an arbitrarily large ambient
multiple on a rectangular collection of pairs times a singleton prime.
Only the singleton interval needs cancellation. -/
theorem lifted_prime_box {d m L Y : ℕ} (hm : 0<m) (χ : DirichletCharacter ℂ d)
    (P : Finset (ℕ × ℕ)) (hLY : L≤Y) (B : ℝ)
    (hB : ∀ y≤Y, ‖∑ p ∈ Nat.primesLE y, χ p‖ ≤ B) :
    ‖boxSum P ((Ioc L Y).filter Nat.Prime)
        (DirichletCharacter.changeLevel (dvd_mul_right d m) χ)‖ ≤
      (P.card:ℝ)*(2*B+m.primeFactors.card) := by
  rw [box_lift_eq]
  let U := unitPairs m P
  let V := unitThird m ((Ioc L Y).filter Nat.Prime)
  have he : boxSum U V χ = (∑ p ∈ U, χ (p.1*p.2:ℕ))*(∑ s ∈ V, χ s) := by
    simp only [boxSum, sum_mul, mul_sum, Nat.cast_mul, map_mul]
    exact sum_comm
  rw [show boxSum (unitPairs m P) (unitThird m ((Ioc L Y).filter Nat.Prime)) χ = _ from he, norm_mul]
  have hfirst : ‖∑ p ∈ U, χ (p.1*p.2:ℕ)‖ ≤ (P.card:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _p ∈ U, (1:ℝ) := sum_le_sum fun p _ => DirichletCharacter.norm_le_one χ _
      _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul,mul_one] using
                    (show (U.card:ℝ) ≤ P.card by exact_mod_cast card_le_card (show U⊆P from filter_subset _ _))
  exact mul_le_mul hfirst (unit_prime_interval hm χ hLY B hB) (norm_nonneg _) (Nat.cast_nonneg _)

end SGSmallBoxes

#print axioms SGSmallBoxes.unit_prime_interval
#print axioms SGSmallBoxes.lifted_prime_box

namespace SGSmallBoxes

open Finset Filter Real Chen SGTriplePrimitive SGTripleImprimitive

/-- Uniform prefix cancellation at the endpoint scale Y, expressed using the
ambient logarithm when Y is at least a fixed positive power of x. -/
private theorem small_prefix_power (K R : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop, ∀ (Y d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d),
      (x:ℝ)^δ ≤ Y → 2≤d → (d:ℝ)≤log (x:ℝ)^R → χ.IsPrimitive →
      ∀ y≤Y, ‖∑ p ∈ Nat.primesLE y, χ p‖ ≤ C*Y/log (x:ℝ)^K := by
  obtain ⟨C,hC,hSW⟩ := SGTriplePrimeCharacter.prime_uniform_prefix K (R+1) (by omega)
  have hlog := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max ((δ⁻¹)^R) 1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hSW.and hlog)
  refine ⟨C*(δ⁻¹)^K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (N:ℝ)]
    with x hx hNδ
  intro Y d _ χ hY hd hdR hχ y hy
  have hyN : N≤Y := by exact_mod_cast hNδ.trans hY
  obtain ⟨hYsw,hYlog⟩ := hN Y hyN
  have hL := log_pos (show (1:ℝ)<x by exact_mod_cast hx)
  have hYL : 0<log (Y:ℝ) := zero_lt_one.trans_le ((le_max_right _ _).trans hYlog)
  have hxpos : (0:ℝ)<x := by positivity
  have hl : log (x:ℝ) ≤ δ⁻¹*log (Y:ℝ) := by
    have hz := log_le_log (rpow_pos_of_pos hxpos δ) hY
    rw [log_rpow hxpos] at hz
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hδ).mpr (by linarith only [hz])
  have hq : (d:ℝ) ≤ log (Y:ℝ)^(R+1) := calc
    _ ≤ log (x:ℝ)^R := hdR
    _ ≤ (δ⁻¹*log (Y:ℝ))^R := pow_le_pow_left₀ hL.le hl R
    _ ≤ _ := by
      rw [mul_pow,pow_succ']
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hYlog) (pow_nonneg hYL.le _)
  refine (hYsw d χ hd hq hχ y hy).trans ?_
  apply (div_le_div_iff₀ (pow_pos hYL K) (pow_pos hL K)).mpr
  have hpow := pow_le_pow_left₀ hL.le hl K
  rw [mul_pow] at hpow
  calc
    _ ≤ (C*Y)*((δ⁻¹)^K*log (Y:ℝ)^K) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-- Primes removed by the complementary modulus have negligible mass even
after demanding an arbitrary ambient logarithmic saving. -/
private theorem blacklist_small (K : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ x : ℕ in atTop, ∀ (Y m : ℕ), 0<m → m≤x → (x:ℝ)^δ≤Y →
      (m.primeFactors.card:ℝ) ≤ (Y:ℝ)/log (x:ℝ)^K := by
  have htwo : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℕ),
    eventually_const_mul_log_pow_le_rpow ((log 2)⁻¹) (K+1) hδ] with x hx hs
  intro Y m hm hmx hY
  have hL := log_pos (show (1:ℝ)<x by exact_mod_cast hx)
  have hcard : (m.primeFactors.card:ℝ) ≤ log (x:ℝ)/log 2 :=
    (le_div_iff₀ htwo).mpr ((primeFactors_card_mul_log_two_le_log hm).trans
      (log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmx)))
  apply (le_div_iff₀ (pow_pos hL K)).mpr
  calc
    _ ≤ (log (x:ℝ)/log 2)*log (x:ℝ)^K := mul_le_mul_of_nonneg_right hcard (pow_nonneg hL.le K)
    _ = (log 2)⁻¹*log (x:ℝ)^(K+1) := by rw [pow_succ]; ring
    _ ≤ _ := hs.trans hY

/-- The two analytic inputs jointly bound the product of the pair count and
the prime-prefix and complementary-modulus errors. -/
theorem small_box_budget (K R : ℕ) {δ A : ℝ} (hδ : 0<δ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop, ∀ (Y m d : ℕ) [NeZero d]
      (χ : DirichletCharacter ℂ d) (P : Finset (ℕ × ℕ)),
      (x:ℝ)^δ ≤ Y → 0<m → m≤x → 2≤d → (d:ℝ)≤log (x:ℝ)^R → χ.IsPrimitive →
      (P.card:ℝ)*Y≤A*x →
      ∃ B : ℝ, (∀ y≤Y, ‖∑ p ∈ Nat.primesLE y, χ p‖ ≤ B) ∧
        (P.card:ℝ)*(2*B+m.primeFactors.card) ≤ C*x/log (x:ℝ)^K := by
  obtain ⟨C,hC,hsw⟩ := small_prefix_power K R hδ
  refine ⟨(2*C+1)*A, by positivity, ?_⟩
  filter_upwards [hsw, blacklist_small K hδ, eventually_ge_atTop (2:ℕ)] with x hx hblack hx2
  intro Y m d _ χ P hY hm hmx hd hdR hχ hP
  have hL := log_pos (show (1:ℝ)<x by exact_mod_cast hx2)
  refine ⟨C*Y/log (x:ℝ)^K,hx Y d χ hY hd hdR hχ,?_⟩
  calc
    _ ≤ (P.card:ℝ)*(2*(C*Y/log (x:ℝ)^K)+Y/log (x:ℝ)^K) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (hblack Y m hm hmx hY)) (by positivity)
    _ = (2*C+1)*((P.card:ℝ)*Y)/log (x:ℝ)^K := by ring
    _ ≤ (2*C+1)*(A*x)/log (x:ℝ)^K := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hP (by positivity)) (pow_nonneg hL.le K)
    _ = _ := by ring

/-- A pointwise bound for every small primitive source lifts to a totient-
weighted ambient-modulus sum with cost K² times a squared harmonic number. -/
theorem small_source_weighted_sum (D K : ℕ) (F : (q : ℕ) → Finset (Source q))
    (f : (q : ℕ) → Source q → ℝ) (M : ℝ) (hM : 0≤M)
    (hK : ∀ q∈Icc 1 D, ∀ s∈F q, s.1.1≤K)
    (hf : ∀ q∈Icc 1 D, ∀ s∈F q, f q s ≤ M) :
    (∑ q ∈ Icc 1 D, (∑ s ∈ F q, f q s)/(q.totient:ℝ)) ≤
      (harmonic D:ℝ)^2 * ((K:ℝ)^2*M) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Chen.BombieriVinogradov.reciprocalTotientSum_le_harmonic_sq D) (by positivity : 0≤(K:ℝ)^2*M))
  unfold Chen.BombieriVinogradov.reciprocalTotientSum
  rw [sum_mul]
  apply sum_le_sum
  intro q hq
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _s ∈ F q, M := sum_le_sum (hf q hq)
    _ = ((F q).card:ℝ)*M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast small_source_card (F q) (hK q hq)) hM

/-- With bounded pair mass times the singleton endpoint, every lift of a
polylogarithmic primitive source enjoys any fixed inverse-log saving. -/
theorem lifted_box_saving (K R : ℕ) {δ A : ℝ} (hδ : 0<δ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop, ∀ (L Y q d : ℕ) [NeZero d]
      (χ : DirichletCharacter ℂ d) (P : Finset (ℕ × ℕ)) (hdq : d∣q),
      (x:ℝ)^δ≤Y → L≤Y → 0<q → q≤x → 2≤d → (d:ℝ)≤log (x:ℝ)^R → χ.IsPrimitive →
      (P.card:ℝ)*Y≤A*x →
      ‖boxSum P ((Ioc L Y).filter Nat.Prime) (DirichletCharacter.changeLevel hdq χ)‖ ≤
        C*x/log (x:ℝ)^K := by
  obtain ⟨C,hC,h⟩ := small_box_budget K R hδ hA
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with x hx
  intro L Y q d _ χ P hdq hY hLY hq hqx hd hdR hχ hP
  obtain ⟨m,rfl⟩ := hdq
  have hm : 0<m := Nat.pos_of_mul_pos_left hq
  have hmx : m≤x := (Nat.le_mul_of_pos_left m (by omega : 0<d)).trans hqx
  obtain ⟨B,hB,hbound⟩ := hx Y m d χ P hY hm hmx hd hdR hχ hP
  exact (lifted_prime_box hm χ P hLY B hB).trans hbound

/-- Character average over the actual primitive sources selected at each
ambient modulus. Each source is lifted to that modulus. -/
noncomputable def sourceBoxTotal (D L Y : ℕ) (P : Finset (ℕ × ℕ)) (F : (q : ℕ) → Finset (Source q)) : ℝ :=
  ∑ q ∈ Icc 1 D, (∑ s ∈ F q, ‖boxSum P ((Ioc L Y).filter Nat.Prime)
    (DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors s.1.2) s.2.1)‖)/(q.totient:ℝ)

/-- Summing the actual lifted character norms over all small conductors and
ambient moduli through x still permits every fixed inverse-log saving. -/
theorem summed_lifted_box_saving (K R : ℕ) {δ A : ℝ} (hδ : 0<δ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop, ∀ (D H L Y : ℕ) (P : Finset (ℕ × ℕ))
      (F : (q : ℕ) → Finset (Source q)),
      D≤x → (H:ℝ)≤log (x:ℝ)^R → (x:ℝ)^δ≤Y → L≤Y → (P.card:ℝ)*Y≤A*x →
      (∀ q∈Icc 1 D, ∀ s∈F q, 2≤s.1.1 ∧ s.1.1≤H) →
      sourceBoxTotal D L Y P F ≤ C*x/log (x:ℝ)^K := by
  obtain ⟨C,hC,h⟩ := lifted_box_saving (K+2*R+2) R hδ hA
  refine ⟨4*C, by positivity, ?_⟩
  filter_upwards [h,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with x hx hL
  change 1 ≤ log (x:ℝ) at hL
  intro D H L Y P F hDx hHR hY hLY hP hF
  let S := log (x:ℝ)
  have hS : 0<S := zero_lt_one.trans_le hL
  have hharm : (harmonic D:ℝ) ≤ 2*S := by
    by_cases hzero : D=0
    · simp [hzero]
      positivity
    have hdpos : (0:ℝ)<D := by exact_mod_cast Nat.pos_of_ne_zero hzero
    have hlog := log_le_log hdpos (show (D:ℝ)≤x by exact_mod_cast hDx)
    dsimp [S]
    linarith only [harmonic_le_one_add_log D,hlog,hL]
  have hHpos : 0 ≤ (harmonic D:ℝ) := by rw [← Chen.lemma6_sum_Icc_inv_eq_harmonic]; positivity
  unfold sourceBoxTotal
  apply le_trans (small_source_weighted_sum D H F _ (C*x/S^(K+2*R+2)) (by positivity)
    (fun q hq s hs => (hF q hq s hs).2) ?_)
  · have hpow : (harmonic D:ℝ)^2 * (H:ℝ)^2 ≤ 4*S^(2*R+2) := calc
      _ ≤ (2*S)^2 * (S^R)^2 := mul_le_mul (pow_le_pow_left₀ hHpos hharm 2)
        (pow_le_pow_left₀ (Nat.cast_nonneg H) hHR 2) (by positivity) (sq_nonneg _)
      _ = _ := by rw [pow_add, pow_mul]; ring
    calc
      _ = ((harmonic D:ℝ)^2*(H:ℝ)^2)*(C*x/S^(K+2*R+2)) := by ring
      _ ≤ 4*S^(2*R+2)*(C*x/S^(K+2*R+2)) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by
        change _ = 4*C*x/S^K
        rw [show K+2*R+2=K+(2*R+2) by omega, pow_add]
        field_simp
        simp only [pow_add]
        ring
  · intro q hq s hs
    obtain ⟨hd,hH⟩ := hF q hq s hs
    letI : NeZero s.1.1 := ⟨by omega⟩
    exact hx L Y q s.1.1 s.2.1 P (Nat.dvd_of_mem_divisors s.1.2) hY hLY
      (mem_Icc.mp hq).1 ((mem_Icc.mp hq).2.trans hDx) hd
      ((show (s.1.1:ℝ)≤H by exact_mod_cast hH).trans hHR) s.2.2 hP

end SGSmallBoxes

#print axioms SGSmallBoxes.small_box_budget
#print axioms SGSmallBoxes.small_source_weighted_sum
#print axioms SGSmallBoxes.lifted_box_saving
#print axioms SGSmallBoxes.summed_lifted_box_saving

namespace SGTripleDistribution

open Finset SophieGermain SGTripleRectClasses
open scoped Classical

private theorem abs_class_test {α : Type*} (S : Finset α) (g : α → ℕ) (m a : ℕ) :
    |∑ z ∈ S, boxClassTest m a (g z)| = classError S g m a := by
  simp only [classError,boxClassTest,sum_sub_distrib,←sum_div,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

private theorem raw_signed {X : ℕ} (v : Window X) (one : Bool) (f : ℕ → ℝ) :
    (∑ n ∈ oddProductWindow (2*v.lo+1) (2*v.hi+1), ((groupedSingletons X n one).card:ℝ)*f n) =
      (if one then (1:ℝ) else 3)*(∑ n ∈ raw v (if one then 1 else 0), f n) +
      (if one then 0 else ∑ n ∈ repeatedRows v, f n) := by
  classical
  let W := oddProductWindow (2*v.lo+1) (2*v.hi+1)
  have hin : ∀ n∈W, n∈Ioc (2*v.lo+1) (2*v.hi+1) ∧ n%2=1 := fun n hn => mem_filter.mp hn
  have hraw (k : ℕ) : W.filter (fun n => n∈raw v k) = raw v k := by
    ext n
    rw [mem_filter]
    exact ⟨And.right,fun hn => ⟨mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.1⟩,hn⟩⟩
  have hrep : W.filter (groupedRepeated X) = repeatedRows v := by
    ext n
    simp only [W,oddProductWindow,repeatedRows,mem_filter,and_assoc]
  have h := grouped_window_sum v one W (fun n => (f n:ℂ)) hin
  cases one <;> simp [hraw,hrep] at h ⊢
  all_goals exact_mod_cast h

/-- Finite class-first discrepancy assembly, retaining the exact multiplicity and
charging the repeated-prime correction only for the zero-mark class. -/
theorem raw_classwise_boxes {X K : ℕ} (v : Window X) (one : Bool) (hK : 0<K) (m a : ℕ) :
    let A := 2*v.lo+1; let B := 2*v.hi+1
    (if one then (1:ℝ) else 3)*classError (raw v (if one then 1 else 0)) id m a ≤
      (∑ i ∈ windowBoxIndices B K, classError (groupedWindowBox X A B K one i) coordinateProduct m a) +
      |∑ z ∈ excessBoxPairs X A B K one, boxClassTest m a (groupedProduct z)| +
      (if one then 0 else classError (repeatedRows v) id m a) := by
  intro A B
  let f := boxClassTest m a
  let c : ℝ := if one then 1 else 3
  let w := ∑ n ∈ raw v (if one then 1 else 0), f n
  let rep := if one then 0 else ∑ n ∈ repeatedRows v, f n
  let exc := ∑ z ∈ excessBoxPairs X A B K one, f (groupedProduct z)
  let box (i : ℕ×ℕ) := ∑ z ∈ groupedWindowBox X A B K one i, f (groupedProduct z)
  have h := groupedBox_partition v one hK f
  dsimp only at h
  rw [raw_signed] at h
  change (∑ i ∈ windowBoxIndices B K, box i) = c*w+rep+exc at h
  have hc : 0≤c := by cases one <;> norm_num [c]
  have hw : |w|=classError (raw v (if one then 1 else 0)) id m a := abs_class_test _ id _ _
  have hr : |rep|=(if one then 0 else classError (repeatedRows v) id m a) := by
    cases one
    · exact abs_class_test _ id _ _
    · simp [rep]
  have hbox (i : ℕ×ℕ) : |box i|=classError (groupedWindowBox X A B K one i) coordinateProduct m a :=
    abs_class_test _ coordinateProduct _ _
  change c*_ ≤ _+|exc|+_
  rw [←hw,←hr,←abs_of_nonneg hc,←abs_mul,
    show c*w=(∑ i ∈ windowBoxIndices B K,box i)-exc-rep by linarith only [h]]
  calc
    _ ≤ (|∑ i ∈ windowBoxIndices B K,box i|+|exc|)+|rep| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by
      exact add_le_add (add_le_add
        ((abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ => hbox i)) le_rfl) le_rfl

theorem raw_boxes_total {X K D : ℕ} (v : Window X) (one : Bool) (hK : 0<K)
    (a : ℕ → ℕ) (ha : ∀ m ∈ Icc 1 D, a m<m ∧ (a m).Coprime m)
    (hrep : BoundsReduced (repeatedRows v) (repeatError X)) :
    let A := 2*v.lo+1; let B := 2*v.hi+1
    (if one then (1:ℝ) else 3)*(∑ m ∈ Icc 1 D, classError (raw v (if one then 1 else 0)) id m (a m)) ≤
      (∑ i ∈ windowBoxIndices B K, ∑ m ∈ Icc 1 D,
        classError (groupedWindowBox X A B K one i) coordinateProduct m (a m)) +
      3*(((2*(B/K)+1:ℕ):ℝ)*(harmonic D:ℝ)^2+2*D) +
      (if one then 0 else ∑ m ∈ Icc 1 D, repeatError X m) := by
  classical
  intro A B
  have hAB : A≤B := by dsimp [A,B]; have ho := v.ordered; omega
  have h := sum_le_sum (s:=Icc 1 D) (fun m _ => raw_classwise_boxes v one hK m (a m))
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_comm (s:=Icc 1 D) (t:=windowBoxIndices B K)] at h
  apply h.trans
  apply add_le_add
  · apply add_le_add_right
    exact excessBoxPairs_total one hK hAB a ha
  · cases one
    · apply sum_le_sum
      intro m hm
      exact hrep m (a m) (mem_Icc.mp hm).1 (ha m hm).1 (ha m hm).2
    · simp

private theorem exists_max_reduced (S : Finset ℕ) (m : ℕ) (hm : 0<m) :
    ∃ a : ℕ, a<m ∧ a.Coprime m ∧ ∀ b : ℕ, b<m → b.Coprime m →
      classError S id m b ≤ classError S id m a := by
  let T := (range m).filter fun a => a.Coprime m
  have hT : T.Nonempty := by
    by_cases h : m=1
    · exact ⟨0,mem_filter.mpr ⟨mem_range.mpr hm,by simp [h]⟩⟩
    · exact ⟨1,mem_filter.mpr ⟨mem_range.mpr (by omega),by simp⟩⟩
  obtain ⟨a,ha,hmax⟩ := exists_max_image T (fun a => classError S id m a) hT
  exact ⟨a,mem_range.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2,
    fun b hb hc => hmax b (mem_filter.mpr ⟨mem_range.mpr hb,hc⟩)⟩

noncomputable def maxReducedSelector (S : Finset ℕ) (m : ℕ) : ℕ :=
  if hm : 0<m then (exists_max_reduced S m hm).choose else 0

noncomputable def maxReducedError (S : Finset ℕ) (m : ℕ) : ℝ :=
  classError S id m (maxReducedSelector S m)

theorem maxReducedSelector_admissible (S : Finset ℕ) {m : ℕ} (hm : 0<m) :
    maxReducedSelector S m<m ∧ (maxReducedSelector S m).Coprime m := by
  rw [maxReducedSelector,dif_pos hm]
  have h := (exists_max_reduced S m hm).choose_spec
  exact ⟨h.1,h.2.1⟩

theorem maxReducedError_nonneg (S : Finset ℕ) (m : ℕ) : 0≤maxReducedError S m := abs_nonneg _

theorem maxReducedError_bounds (S : Finset ℕ) : BoundsReduced S (maxReducedError S) := by
  intro m a hm ha hc
  change classError S id m a ≤ classError S id m (maxReducedSelector S m)
  rw [maxReducedSelector,dif_pos hm]
  exact (exists_max_reduced S m hm).choose_spec.2.2 a ha hc

/-- The actual maximal reduced-class majorant satisfies the assembly bound. This
form eliminates the repeated-prime estimate using its proved power saving,
uniformly over all windows and every level up to the square root. -/
theorem raw_max_boxes_total :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ (v : Window X) (one : Bool) (K D : ℕ),
      0<K → (D:ℝ)≤Real.sqrt (cap X) →
    let A := 2*v.lo+1; let B := 2*v.hi+1
    let S := raw v (if one then 1 else 0)
    (if one then (1:ℝ) else 3)*(∑ m ∈ Icc 1 D, maxReducedError S m) ≤
      (∑ i ∈ windowBoxIndices B K, ∑ m ∈ Icc 1 D,
        classError (groupedWindowBox X A B K one i) coordinateProduct m (maxReducedSelector S m)) +
      3*(((2*(B/K)+1:ℕ):ℝ)*(harmonic D:ℝ)^2+2*D) +
      (if one then 0 else 5*(cap X:ℝ)^(27/32:ℝ)) := by
  filter_upwards [repeated_window_distribution] with X hX
  intro v one K D hK hD A B S
  have h := raw_boxes_total (D:=D) v one hK (maxReducedSelector S)
    (fun m hm => maxReducedSelector_admissible S (mem_Icc.mp hm).1) (hX.1 v)
  apply h.trans
  apply add_le_add_right
  cases one
  · exact hX.2 D hD
  · simp

end SGTripleDistribution

#print axioms SGTripleDistribution.raw_classwise_boxes
#print axioms SGTripleDistribution.raw_boxes_total
#print axioms SGTripleDistribution.maxReducedError_bounds
#print axioms SGTripleDistribution.raw_max_boxes_total

namespace SGTripleDistribution

open Finset Filter Real SophieGermain SGDirectRosser Chen Chen.LinearSieve
open scoped Topology

private theorem cap_atTop : Tendsto (fun X : ℕ => (cap X:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun X => by exact_mod_cast (show X≤cap X by unfold cap; omega))
    tendsto_natCast_atTop_atTop

/-- The literal modulus cutoff in ReducedBV lies below a fixed power strictly
less than one half; the slack absorbs the fixed modulus and both roundings. -/
theorem bv_level_slack (Q : ℕ) {a : ℝ} (ha : 0<a) (ha' : a<1/4) :
    ∀ᶠ X : ℕ in atTop, 2*(Q*squareLevel a X) ≤ ⌊(cap X:ℝ)^(a+1/4)⌋₊ := by
  have hh := ((tendsto_rpow_atTop (by linarith : 0<1/4-a)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (8*(Q:ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ),hh] with X hx hQ
  have hx1 : (1:ℝ)≤X := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans_le hx1
  have hr := one_le_rpow hx1 ha.le
  have hz : ((powerSieveCutoff a X+1:ℕ):ℝ) ≤ 2*(X:ℝ)^a := by
    rw [Nat.cast_add_one]
    have hfl : (powerSieveCutoff a X:ℝ) ≤ (X:ℝ)^a := Nat.floor_le (rpow_nonneg hx0.le a)
    linarith
  have hxcap : (X:ℝ) ≤ cap X := by exact_mod_cast (show X≤cap X by unfold cap; omega)
  apply Nat.le_floor
  calc
    ((2*(Q*squareLevel a X):ℕ):ℝ) =
        2*(Q:ℝ)*((powerSieveCutoff a X+1:ℕ):ℝ)^2 := by simp [squareLevel]; ring
    _ ≤ 2*(Q:ℝ)*(2*(X:ℝ)^a)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz _) (by positivity)
    _ = (8*(Q:ℝ))*((X:ℝ)^a*(X:ℝ)^a) := by ring
    _ ≤ (X:ℝ)^(1/4-a)*((X:ℝ)^a*(X:ℝ)^a) := mul_le_mul_of_nonneg_right hQ (by positivity)
    _ = (X:ℝ)^(a+1/4) := by rw [← rpow_add hx0, ← rpow_add hx0]; congr 1; ring
    _ ≤ _ := rpow_le_rpow hx0.le hxcap (by linarith)

/-- A saving of three more logarithms than the short-window exponent is
enough for the little-oh discrepancy required on that window family. -/
theorem log_error_on_windows (v : (X : ℕ) → Window X) (j : ℕ)
    (hv : InverseLogWindows v j) {Q : ℕ} (hQ : 0<Q) {E : ℕ → ℝ} {C : ℝ}
    (hC : 0≤C) (hE : ∀ᶠ X : ℕ in atTop, E X ≤ C*(cap X)/(log (cap X))^(j+3)) :
    Upper (fun X => scale (v X) Q) E 0 := by
  let κ := 2*twinConstant/(admissibleClasses Q:ℝ)
  have hκ : 0<κ := by
    dsimp [κ]
    rw [show 2*twinConstant/(admissibleClasses Q:ℝ) = 2*(Chen.chenConst Q/Q.totient) by
      rw [chenConst_div_totient_eq Q hQ]; ring]
    have hc := Chen.twinConst_pos.trans_le (Chen.twinConst_le_chenConst Q)
    have hφ : (0:ℝ)<Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
    positivity
  obtain ⟨d,_,hd,_,hwin⟩ := hv
  intro ε hε
  have hconst : 0<ε*κ*d := by positivity
  have ht := (tendsto_log_atTop.comp cap_atTop).eventually_ge_atTop (5*C/(ε*κ*d))
  filter_upwards [hE,hwin,ht,eventually_ge_atTop (2:ℕ)] with X herr hw hlarge hx
  let L := log (cap X:ℝ)
  let h : ℝ := ((v X).hi-(v X).lo:ℕ)
  have hxpos : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hxcap : (X:ℝ)≤cap X := by exact_mod_cast (show X≤cap X by unfold cap; omega)
  have hL : 0<L := log_pos (hxpos.trans_le hxcap)
  have hbase : d*(X:ℝ)≤h*L^j := by
    have hlow := (div_le_iff₀ (pow_pos (log_pos hxpos) j)).mp hw.1
    exact hlow.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (log_pos hxpos).le (log_le_log (zero_lt_one.trans hxpos) hxcap) j)
      (Nat.cast_nonneg _))
  have hfive : (cap X:ℝ)≤5*X := by exact_mod_cast (show cap X≤5*X by unfold cap; omega)
  change 5*C/(ε*κ*d) ≤ L at hlarge
  have hc : 5*C≤ε*κ*d*L := by linarith only [(div_le_iff₀ hconst).mp hlarge]
  have hprod : C*(cap X:ℝ)≤(ε*κ*h)*L^(j+1) := by
    calc
      _ ≤ C*(5*X) := mul_le_mul_of_nonneg_left hfive hC
      _ = (5*C)*X := by ring
      _ ≤ (ε*κ*d*L)*X := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg X)
      _ = (ε*κ*L)*(d*X) := by ring
      _ ≤ (ε*κ*L)*(h*L^j) := mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = _ := by rw [pow_succ]; ring
  change E X ≤ (0+ε)*(κ*h/L^2)
  rw [zero_add]
  refine herr.trans ?_
  change C*(cap X:ℝ)/L^(j+3) ≤ _
  calc
    _ ≤ ((ε*κ*h)*L^(j+1))/L^(j+3) := div_le_div_of_nonneg_right hprod (by positivity)
    _ = _ := by rw [show j+3=(j+1)+2 by omega, pow_add L (j+1) 2]; field_simp

/-- Uniform reduced-class discrepancies on any fixed sub-square-root level
imply the project's original moving-window statement. A single choice of the
logarithmic saving suffices for all requested additive epsilons. -/
theorem reducedBV_of_fixed_power (v : (X : ℕ) → Window X) (j : ℕ)
    (hv : InverseLogWindows v j) {Q : ℕ} (hQ : 0<Q) (k : ℕ) {a : ℝ}
    (ha : 0<a) (ha' : a<1/4) (E : ℕ → ℕ → ℝ) (hE : ∀ X m,0≤E X m)
    (hclass : ∀ᶠ X in atTop, BoundsReduced (raw (v X) k) (E X))
    {C : ℝ} (hC : 0≤C)
    (herr : ∀ᶠ X : ℕ in atTop,
      (∑ m ∈ Icc 1 ⌊(cap X:ℝ)^(a+1/4)⌋₊, E X m) ≤ C*(cap X)/(log (cap X))^(j+3)) :
    ReducedBV v Q k a := by
  refine ⟨E,hE,hclass,log_error_on_windows v j hv hQ hC ?_⟩
  filter_upwards [herr,bv_level_slack Q ha ha'] with X h hx
  exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hx)
    (fun m _ _ => hE X m)).trans h

end SGTripleDistribution

#print axioms SGTripleDistribution.bv_level_slack
#print axioms SGTripleDistribution.log_error_on_windows
#print axioms SGTripleDistribution.reducedBV_of_fixed_power

namespace SGTripleDistribution

/-- Combine the box count, conductor blocks and boundary layers on a fixed
logarithmic scale. All inputs are real majorants for the actual integer counts. -/
theorem triple_budget_cost (A : ℕ) {L x boxes blocks harm strip level rep c d : ℝ}
    (hL : 1 ≤ L) (hx : 0 ≤ x) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hj : 0 ≤ blocks) (hh : 0 ≤ harm)
    (hboxes : boxes ≤ 8 * L^(A+5)) (hblocks : blocks ≤ 4*L) (hharm : harm ≤ 2*L)
    (hstrip : strip ≤ x/L^(A+4)) (hlevel : level ≤ x/L^(A+4))
    (hone : 1 ≤ x/L^(A+4)) (hrep : rep ≤ x/L^A) :
    boxes * (c*x/L^(2*A+12) + blocks*(harm^2*(4*d*x/L^(2*A+12)))) +
        3*((2*strip+1)*harm^2 + 2*level) + rep ≤
      (8*(c+64*d)+43)*x/L^A := by
  have hLp : 0<L := zero_lt_one.trans_le hL
  have hsq : harm^2 ≤ (2*L)^2 := pow_le_pow_left₀ hh hharm _
  have hL3 : 1 ≤ L^3 := one_le_pow₀ hL
  have hL2 : 1 ≤ L^2 := one_le_pow₀ hL
  have hpmono (i j : ℕ) (h : i ≤ j) : L^i ≤ L^j := pow_le_pow_right₀ hL h
  have hinner :
      c*x/L^(2*A+12) + blocks*(harm^2*(4*d*x/L^(2*A+12))) ≤
      (c+64*d)*x*L^3/L^(2*A+12) := by
    calc
      _ ≤ (c*x/L^(2*A+12))*L^3 + (4*L)*((2*L)^2*(4*d*x/L^(2*A+12))) := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) hL3
      _ = _ := by ring
  have hboxcost :
      boxes * (c*x/L^(2*A+12) + blocks*(harm^2*(4*d*x/L^(2*A+12)))) ≤
        8*(c+64*d)*x/L^A := by
    calc
      _ ≤ (8*L^(A+5))*((c+64*d)*x*L^3/L^(2*A+12)) :=
        mul_le_mul hboxes hinner (by positivity) (by positivity)
      _ = (8*(c+64*d)*x)*(L^(A+8)/L^(2*A+12)) := by
        rw [show A+8 = (A+5)+3 by omega,pow_add]; ring
      _ ≤ (8*(c+64*d)*x)*(1/L^A) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (div_le_div_iff₀ (pow_pos hLp _) (pow_pos hLp _)).mpr
        rw [←pow_add,one_mul]
        exact hpmono _ _ (by omega)
      _ = _ := by ring
  have hbd :
      3*((2*strip+1)*harm^2 + 2*level) ≤ 42*x/L^A := by
    have hstrip' : 2*strip+1 ≤ 3*(x/L^(A+4)) := by linarith
    have hlevel' : 2*level ≤ 2*(x/L^(A+4))*L^2 :=
      (mul_le_mul_of_nonneg_left hlevel (by norm_num : (0:ℝ)≤2)).trans
        (le_mul_of_one_le_right (by positivity) hL2)
    calc
      _ ≤ 3*((3*(x/L^(A+4)))*(2*L)^2+2*(x/L^(A+4))*L^2) := by
        gcongr
      _ = (42*x)*(L^2/L^(A+4)) := by ring
      _ ≤ (42*x)*(1/L^A) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (div_le_div_iff₀ (pow_pos hLp _) (pow_pos hLp _)).mpr
        rw [←pow_add,one_mul]
        exact hpmono _ _ (by omega)
      _ = _ := by ring
  linarith only [hboxcost,hbd,hrep,
    (show (8*(c+64*d)+43)*x/L^A = 8*(c+64*d)*x/L^A + 42*x/L^A + x/L^A by ring)]

end SGTripleDistribution

#print axioms SGTripleDistribution.triple_budget_cost
