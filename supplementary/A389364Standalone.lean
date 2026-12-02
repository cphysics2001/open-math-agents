import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-!
# The last new terms in OEIS A389364

SPDX-License-Identifier: Apache-2.0

Conjecture: Karl-Heinz Hofmann, https://oeis.org/A389364 (OEIS Foundation, CC BY-SA 4.0).
Original Lean classification and finite certificate: Robert Leshner (@rleshner),
https://github.com/lefttosolve2/open-math-agents/pull/113732, November 29, 2026.
The decimal-carry argument is from Alireza Karimi (@alireza-karimi),
https://github.com/lefttosolve2/open-math-agents/pull/100959.

Changes by @cphysics2001 with Codex, December 2, 2026: a self-contained
formulation using division chains, removal of digit-sum-ten steps, verification
of the two new endpoints, and a bridge from these chains to Leshner's certificate.
The file can be checked using Lean 4.32.2 and Mathlib.

A new term cannot be obtained from an earlier term by appending one or more
zeros. The conjecture names the two largest such terms, in increasing order.
-/

namespace OMA.S_oeis_a389364

def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-- A two-digit Harshad stopping value with digit sum ten. -/
def Terminal (r : ℕ) : Prop :=
  10 ≤ r ∧ r < 100 ∧ digitSum r = 10 ∧ ¬ 10 ∣ r

/-- Exactly `k` successful digit-sum divisions lead from `n` to a terminal. -/
inductive Chain : ℕ → ℕ → Prop where
  | stop {r} (hr : Terminal r) : Chain 0 r
  | step {k x y} (tail : Chain k y) (hd : 1 < digitSum x)
      (hxy : x = digitSum x * y) : Chain (k + 1) x

/-- Positive-length chains start at a Harshad number, as required by A389364. -/
def Member (n : ℕ) : Prop :=
  ∃ k, 0 < k ∧ Chain k n ∧ (Nat.digits 10 n).length = k + 2

def NewTerm (n : ℕ) : Prop :=
  Member n ∧ ¬ ∃ m e : ℕ, m < n ∧ Member m ∧ 0 < e ∧ n = 10 ^ e * m

end OMA.S_oeis_a389364

/-! A digit-sum division by ten can be removed anywhere along a chain.
This leaves only chains avoiding such a division to classify, and two explicit
numbers to verify. Source: https://oeis.org/A389364. -/

namespace OMA.R_oeis_a389364_R1

open OMA.S_oeis_a389364

def H1 : Prop := ∀ k n : ℕ, Chain (k + 1) n →
  (∃ i < k + 1, digitSum ((fun t => t / digitSum t)^[i] n) = 10) →
    ∃ m, n = 10 * m ∧ Chain k m

def H2 : Prop := ∀ k n : ℕ, 0 < k → Chain k n →
  (Nat.digits 10 n).length = k + 2 → 9723402 ≤ n →
  (∀ i < k, digitSum ((fun t => t / digitSum t)^[i] n) ≠ 10) →
    n = 9723402 ∨ n = 74401740

def H3 : Prop := NewTerm 9723402 ∧ NewTerm 74401740

theorem main : H1 → H2 → H3 → (∀ n : ℕ, 9723402 ≤ n → (OMA.S_oeis_a389364.NewTerm n ↔ n = 9723402 ∨ n = 74401740)) := by
  intro peel classify endpoints n hn
  constructor
  · intro hnew
    obtain ⟨⟨k, hk, hc, hl⟩, hprimitive⟩ := hnew
    apply classify k n hk hc hl hn
    intro i hi hs
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    obtain ⟨m, hm, hmchain⟩ := peel j n hc ⟨i, hi, hs⟩
    have hmpos : 0 < m := by omega
    have hj : 0 < j := by
      by_contra! hz
      obtain rfl : j = 0 := by omega
      cases hmchain with
      | stop hr => have hsmall := hr.2.1; omega
    apply hprimitive
    refine ⟨m, 1, by omega, ⟨j, hj, hmchain, ?_⟩, by decide, by simpa using hm⟩
    rw [hm, Nat.digits_base_mul (by decide : 1 < 10) hmpos] at hl
    simp only [List.length_cons] at hl
    omega
  · rintro (rfl | rfl)
    · exact endpoints.1
    · exact endpoints.2

end OMA.R_oeis_a389364_R1

/-! Deleting a division by ten preserves all the other digit-sum divisions,
because multiplying a positive integer by ten preserves its digit sum. -/

open OMA.S_oeis_a389364

private theorem chain_positive {k n : ℕ} (h : Chain k n) : 0 < n := by
  induction h with
  | stop hr => exact Nat.lt_of_lt_of_le (by decide : 0 < 10) hr.1
  | step _ hd he ih => exact he ▸ Nat.mul_pos (by omega) ih

private theorem digit_sum_ten_step : OMA.R_oeis_a389364_R1.H1 := by
  intro k
  induction k with
  | zero =>
    rintro n hc ⟨i, hi, hs⟩
    obtain rfl : i = 0 := by omega
    simp at hs
    cases hc with
    | step ht _ hxy => exact ⟨_, by simpa [hs] using hxy, ht⟩
  | succ k ih =>
    rintro n hc ⟨i, hi, hs⟩
    cases hc with
    | @step _ _ y ht hd hxy =>
      cases i with
      | zero =>
        simp at hs
        exact ⟨y, by simpa [hs] using hxy, ht⟩
      | succ i =>
        have hnext : n / digitSum n = y := by
          have h := congrArg (fun t => t / digitSum n) hxy
          simpa [Nat.mul_div_cancel_left _ (show 0 < digitSum n by omega)] using h
        rw [Function.iterate_succ_apply] at hs
        change digitSum ((fun t => t / digitSum t)^[i] (n / digitSum n)) = 10 at hs
        rw [hnext] at hs
        obtain ⟨m, hm, hchain⟩ := ih y ht ⟨i, by omega, hs⟩
        let z := digitSum n * m
        have hz : 0 < z := Nat.mul_pos (by omega) (chain_positive hchain)
        have hxz : n = 10 * z := by
          calc n = digitSum n * (10 * m) := hxy.trans (congrArg (digitSum n * ·) hm)
               _ = 10 * z := by dsimp [z]; ac_rfl
        have hsxz : digitSum n = digitSum z := by
          conv_lhs => rw [hxz]
          simp [digitSum, Nat.digits_base_mul (by decide : 1 < 10) hz]
        exact ⟨z, hxz, Chain.step hchain (by omega) (congrArg (· * m) hsxz)⟩

/-! Apache-2.0. Adapted on 2026-12-02. The finite-layer certificate and growth estimates are from Robert Leshner
(@rleshner), open-math-agents PR #113732, 2026-11-29.
https://github.com/lefttosolve2/open-math-agents/pull/113732
The decimal carry certificate credits Alireza Karimi; see its source notice below.
This version connects the result to the division-chain predicate of our reduction. -/

namespace A389364Certificate

def ds (n : ℕ) : ℕ := (Nat.digits 10 n).sum
def digits (n : ℕ) : ℕ := (Nat.digits 10 n).length

/-- Reverse the ordinary Harshad divisions, recording their exact number.
The predicate on divisors allows the proof to track steps of digit sum ten. -/
inductive Walk (allow : ℕ → Prop) (root : ℕ) : ℕ → ℕ → Prop
  | start : Walk allow root 0 root
  | step {k y s : ℕ} (tail : Walk allow root k y) (positive : 2 ≤ s)
      (allowed : allow s) (sum_eq : ds (s*y)=s) : Walk allow root (k+1) (s*y)

def clean (s : ℕ) : Prop := s≠10

def small (y k : ℕ) : Prop :=
  if y%9=1 then y < 5000*10^k
  else if y%3=1 then y < 500*10^k
  else 7*y < 1000*10^k

instance (y k : ℕ) : Decidable (small y k) := by unfold small;infer_instance

end A389364Certificate

namespace A389364Certificate
namespace Growth

/- The decimal carry proof through no_four_nines is adapted from Alireza Karimi
(@alireza-karimi), open-math-agents PR #100959, proofs/oeis-a389302.lean,
Git blob 3715c40adbd47a9b84ed1464d57cbc43e3a4444c (Apache-2.0).
The potential and descendant bounds below concern the two-digit-root problem. -/
private theorem ds_divMod (x : ℕ) : ds x = x % 10 + ds (x / 10) := by
  by_cases h : x = 0
  · subst x
    simp [ds]
  · simp only [ds, Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) h,
      List.sum_cons]

private theorem ds_pos {x : ℕ} (hx : 0 < x) : 0 < ds x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [ds_divMod]
    have h := Nat.mod_add_div x 10
    by_cases hq : x / 10 = 0
    · omega
    · have hp := ih (x / 10) (Nat.div_lt_self hx (by decide)) (by omega)
      omega

private theorem ds_shift (x e : ℕ) : ds (x * 10 ^ e) = ds x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [mul_comm, ds, Nat.digits_base_pow_mul (by decide : 1 < (10 : ℕ)) (by omega)]
    simp [ds]

private theorem ds_digit (y d : ℕ) (hd : d < 10) :
    ds (10 * y + d) = d + ds y := by
  rw [ds_divMod]
  have hm : (10 * y + d) % 10 = d := by omega
  have hq : (10 * y + d) / 10 = y := by omega
  rw [hm, hq]

private theorem carry_step (y d c : ℕ) (hd : d < 10) (hc : c < 10) :
    ds (9 * (10 * y + d) + c) =
      if c < d then (10 + c - d) + ds (9 * y + (d - 1))
      else (c - d) + ds (9 * y + d) := by
  split_ifs with h
  · have he : 9 * (10 * y + d) + c =
        10 * (9 * y + (d - 1)) + (10 + c - d) := by omega
    rw [he, ds_digit _ _ (by omega)]
  · have he : 9 * (10 * y + d) + c = 10 * (9 * y + d) + (c - d) := by omega
    rw [he, ds_digit _ _ (by omega)]

private theorem carry_lower (x c : ℕ) (hc : c < 10) : c ≤ ds (9 * x + c) := by
  induction x using Nat.strong_induction_on generalizing c with
  | h x ih =>
    by_cases hx : x = 0
    · have hh := ds_digit 0 c hc
      simp only [Nat.mul_zero, Nat.zero_add] at hh
      rw [hx, mul_zero, zero_add, hh]
      exact Nat.le_add_right _ _
    · have hy : x / 10 < x := Nat.div_lt_self (by omega) (by decide)
      have hd : x % 10 < 10 := Nat.mod_lt _ (by decide)
      have hh : 9 * x + c = 9 * (10 * (x / 10) + x % 10) + c := by omega
      rw [hh, carry_step _ _ _ hd hc]
      split_ifs
      · have := ih (x / 10) hy (x % 10 - 1) (by omega)
        omega
      · have := ih (x / 10) hy (x % 10) hd
        omega

/-- Read the nonzero digits from least significant to most significant. -/
private def descending : ℕ → ℕ → ℕ → List ℕ
  | 0, s, _ => if s = 0 then [0] else []
  | f + 1, s, c =>
      if s = 0 then [0]
      else (List.range c).flatMap fun j =>
        (descending f (s - (j + 1)) (j + 1)).map fun y => 10 * y + (j + 1)

private theorem carry_equal_mem (f x c : ℕ) (hc : c < 10) (hf : ds x ≤ f)
    (he : ds (9 * x + c) = c) : x ∈ descending f (ds x) c := by
  induction f generalizing x c with
  | zero =>
    have hx : x = 0 := by
      by_contra h
      have := ds_pos (x := x) (by omega)
      omega
    simp [hx, descending, ds]
  | succ f ih =>
    by_cases hx : x = 0
    · simp [hx, descending, ds]
    · let d := x % 10
      let y := x / 10
      have hd : d < 10 := Nat.mod_lt _ (by decide)
      have hx' : x = 10 * y + d := by
        dsimp [y, d]
        omega
      have hs : ds x = d + ds y := by rw [hx', ds_digit _ _ hd]
      rw [hx', carry_step _ _ _ hd hc] at he
      have hdc : d ≤ c := by
        by_contra h
        have hl := carry_lower y (d - 1) (by omega)
        rw [if_pos (by omega : c < d)] at he
        omega
      rw [if_neg (by omega : ¬ c < d)] at he
      have hey : ds (9 * y + d) = d := by omega
      have hdp : 0 < d := by
        by_contra h
        have hd0 : d = 0 := by omega
        have hy : 0 < 9 * y := by omega
        have hpos := ds_pos hy
        simp [hd0] at hey
        omega
      have hm := ih y d hd (by omega) hey
      have hp := ds_pos (x := x) (by omega)
      rw [descending, if_neg hp.ne', List.mem_flatMap]
      refine ⟨d - 1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨y, ?_, ?_⟩⟩
      · rwa [Nat.sub_add_cancel hdp, show ds x - d = ds y by omega]
      · rw [Nat.sub_add_cancel hdp, ← hx']

private theorem strip_zeroes {x : ℕ} (hx : 0 < x) :
    ∃ u e : ℕ, x = u * 10 ^ e ∧ 0 < u % 10 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x % 10 = 0
    · obtain ⟨u, e, hu, hpos⟩ := ih (x / 10) (Nat.div_lt_self hx (by decide)) (by omega)
      refine ⟨u, e + 1, ?_, hpos⟩
      have hh : x = (x / 10) * 10 := by omega
      nth_rw 1 [hh]
      rw [hu, pow_succ, mul_assoc]
    · exact ⟨x, 0, by simp, by omega⟩

private def singleCarry : List ℕ :=
  (List.range 9).flatMap fun d =>
    (descending 9 (8 - d) d).map fun y => 10 * y + (d + 1)

private theorem singleCarry_mem {x : ℕ} (hd : 0 < x % 10) (hs : ds x = 9)
    (h9 : ds (9 * x) = 9) : x ∈ singleCarry := by
  let d := x % 10
  let y := x / 10
  have hd' : d < 10 := Nat.mod_lt _ (by decide)
  have hx : x = 10 * y + d := by
    dsimp [y, d]
    omega
  have hsum : ds y = 9 - d := by
    rw [hx, ds_digit _ _ hd'] at hs
    omega
  have he : ds (9 * y + (d - 1)) = d - 1 := by
    rw [hx, ← Nat.add_zero (9 * (10 * y + d)), carry_step _ _ 0 hd' (by decide),
      if_pos hd] at h9
    omega
  have hm := carry_equal_mem 9 y (d - 1) (by omega) (by omega) he
  rw [singleCarry, List.mem_flatMap]
  refine ⟨d - 1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨y, ?_, ?_⟩⟩
  · rwa [show 8 - (d - 1) = ds y by omega]
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ d), ← hx]

private theorem singleCarry_check : singleCarry.all (fun x => x % 729 != 0) = true := by
  decide +kernel

private theorem no_four_nines {x : ℕ} (h : 729 ∣ x) (hs : ds x = 9)
    (h9 : ds (9 * x) = 9) : False := by
  have hx : 0 < x := by
    by_contra h
    have hx : x = 0 := by omega
    simp [hx, ds] at hs
  obtain ⟨u, e, rfl, hu⟩ := strip_zeroes hx
  rw [ds_shift] at hs
  rw [← mul_assoc, ds_shift] at h9
  have hc : Nat.Coprime 729 (10 ^ e) := (by decide : Nat.Coprime 729 10).pow_right e
  have hm := singleCarry_mem hu hs h9
  have hz := List.all_eq_true.mp singleCarry_check u hm
  have hdu : 729 ∣ u := hc.dvd_of_dvd_mul_right h
  have hmod := Nat.mod_eq_zero_of_dvd hdu
  simp [hmod] at hz

private def mature (y : ℕ) : ℕ :=
  if ds y ≠ 9 then 729 else if 729 ∣ y then 1000 else if 81 ∣ y then 900
  else if 9 ∣ y then 810 else 729

private def weight (y : ℕ) : ℕ :=
  if y%9 = 1 then 20 else if y%3 = 1 then 200 else mature y

private theorem mature_bounds (y : ℕ) : 729 ≤ mature y ∧ mature y ≤ 1000 := by
  unfold mature; split_ifs <;> decide

private theorem wt_top (y : ℕ) : weight y ≤ 1000 := by
  unfold weight; split_ifs <;> first | decide | exact (mature_bounds _).2

private theorem nine_raise {y : ℕ} (hs : ds (9*y)=9) :
    10 * mature y ≤ 9 * mature (9*y) := by
  have h9 : 9 ∣ 9*y := dvd_mul_right _ _
  have h81 (h : 9 ∣ y) : 81 ∣ 9*y := by obtain ⟨z,rfl⟩ := h; exact ⟨z,by ring⟩
  have h729 (h : 81 ∣ y) : 729 ∣ 9*y := by obtain ⟨z,rfl⟩ := h; exact ⟨z,by ring⟩
  by_cases hy : ds y=9
  · have hn : ¬729 ∣ y := fun h => no_four_nines h hy hs
    simp only [mature,hs,hy,ne_eq,not_true_eq_false,if_false,if_neg hn,if_pos h9]
    by_cases e : 81 ∣ y
    · simp [e,h729 e]
    · by_cases f : 9 ∣ y
      · simp only [if_neg e,if_pos f,if_pos (h81 f)]
        split_ifs <;> decide
      · simp only [if_neg e,if_neg f]; split_ifs <;> decide
  · simp only [mature,if_pos hy,hs,ne_eq,not_true_eq_false,if_false,if_pos h9]
    split_ifs <;> decide

private theorem res_table (a b : Fin 9)
    (h : a.val*b.val%9 = b.val) :
    (a.val%3 ≠ 1 → b.val=0) ∧ (a.val%3=1 → a.val≠1 → b.val%3=0) := by
  revert a b
  decide +kernel

private theorem advance (s y : ℕ) (hpos : 2 ≤ s) (hc : clean s) (hs : ds (s*y)=s) :
    10 * weight y ≤ s * weight (s*y) := by
  have hds : ds (s*y)%9 = (s*y)%9 := (Nat.modEq_digits_sum 9 10 (by decide) _).symm
  rw [hs] at hds
  have hm : s%9 = (s*y)%9 := hds
  have h3a : (s%9)%3=s%3 := Nat.mod_mod_of_dvd _ (by decide)
  have h3b : (y%9)%3=y%3 := Nat.mod_mod_of_dvd _ (by decide)
  have tab := res_table ⟨y%9,Nat.mod_lt _ (by decide)⟩ ⟨s%9,Nat.mod_lt _ (by decide)⟩
      (by dsimp; rw [←Nat.mul_mod,mul_comm];exact hm.symm)
  dsimp only at tab
  rw [h3b,h3a] at tab
  have hz3 : (s*y)%3=s%3 := by
    have e := congrArg (fun a : ℕ => a%3) hm
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] using e.symm
  by_cases h1 : y%9=1
  · rw [weight,if_pos h1]
    by_cases sout : (s*y)%9=1
    · have hs10 : s≠10 := hc
      have slo : 10 ≤ s := by omega
      simp only [weight,if_pos sout]; omega
    · by_cases mid : (s*y)%3=1
      · simp only [weight,if_neg sout,if_pos mid]; omega
      · simp only [weight,if_neg sout,if_neg mid]
        have bound := (mature_bounds (s*y)).1
        nlinarith [Nat.mul_le_mul hpos bound]
  · by_cases hm3 : y%3=1
    · have sm := tab.2 hm3 h1
      have s3 : 3 ≤ s := by omega
      have out1 : (s*y)%9≠1 := by omega
      have out2 : (s*y)%3≠1 := by omega
      simp only [weight,if_neg h1,if_pos hm3,if_neg out1,if_neg out2]
      exact (by norm_num : 10*200 ≤ 3*729) |>.trans (Nat.mul_le_mul s3 (mature_bounds _).1)
    · have sm := tab.1 hm3
      have out1 : (s*y)%9≠1 := by omega
      have out2 : (s*y)%3≠1 := by omega
      simp only [weight,if_neg h1,if_neg hm3,if_neg out1,if_neg out2]
      by_cases he : s=9
      · subst s; exact nine_raise hs
      · have h18 : 18 ≤ s := by omega
        calc
          10 * mature y ≤ 10 * 1000 := Nat.mul_le_mul_left _ (mature_bounds _).2
          _ ≤ 18 * 729 := by decide
          _ ≤ s * mature (s*y) := Nat.mul_le_mul h18 (mature_bounds _).1

private theorem walk_bound {y j z : ℕ} (H : Walk clean y j z) :
    weight y * y * 10^j ≤ weight z * z := by
  induction H with
  | start => simp
  | @step k u s _ hp hc hs ih =>
    have h := advance s u hp hc hs
    calc
      weight y*y*10^(k+1) = (weight y*y*10^k)*10 := by rw [pow_succ]; ring
      _ ≤ (weight u * u)*10 := Nat.mul_le_mul_right _ ih
      _ = 10*weight u*u := by ring
      _ ≤ (s*weight (s*u))*u := Nat.mul_le_mul_right _ h
      _ = weight (s*u)*(s*u) := by ring

end Growth

theorem viable {k j y z : ℕ} (_hy : 0<y) (H : Walk clean y j z)
    (endBound : z < 10^(k+j+2)) : small y k := by
  have hw := Growth.walk_bound H
  have hr : Growth.weight z*z ≤ 1000*z := Nat.mul_le_mul_right _ (Growth.wt_top _)
  have hh : 1000*z < 1000*10^(k+j+2) := Nat.mul_lt_mul_of_pos_left endBound (by decide)
  have he : 1000*10^(k+j+2) = (100000*10^k)*10^j := by
    rw [pow_add,pow_add]; ring
  rw [he] at hh
  have h := Nat.lt_of_mul_lt_mul_right (hw.trans_lt (hr.trans_lt hh))
  unfold small Growth.weight at *
  split_ifs at h ⊢ <;> first | omega | nlinarith [Nat.mul_le_mul_right y (Growth.mature_bounds y).1]

end A389364Certificate

namespace A389364Certificate

def roots : List ℕ := [19, 28, 37, 46, 55, 64, 73, 82, 91]

def layer : ℕ → List ℕ
  | 0 => [
  19,28,37,46,55,64,73,82,91]
  | 1 => [
  110,111,112,114,133,140,152,171,209,220,222,224,
  228,230,247,252,266,285,308,320,322,330,333,336,
  364,392,399,407,410,414,440,444,448,476,481,506,
  511,512,518,552,555,588,592,605,629,644,660,666,
  690,704,715,736,770,777,782,803,825,828,832,874,
  880,888,902,935,960,966,990,999,1066,1088,1092,1095,
  1148,1168,1183,1274,1365,1387,1394,1456,1558,1729]
  | 2 => [
  1008,1026,1260,1320,1344,1680,1980,2016,2052,2070,2223,2394,
  2640,2688,2736,2793,2997,3024,3078,3705,3762,3960,4032,4446,
  4536,4830,5187,5460,5544,5760,5928,5940,5994,6048,6132,6210,
  6552,6669,6720,6762,7056,7104,7182,7215,7326,7380,7452,7644,
  7695,7728,7920,8064,8694,8736,8991,9108,9216,9324,9408,9828,
  10332,10512,10560,10584,10656,10725,10890,10989,11362,11592,11880,11988,
  12103,12236,12480,12672,12870,12987,13104,13248,13797,13860,13986,14016,
  14022,14076,16606,18031,19228,20254,22192,26353,29602,32851,34276,34675,
  38038,38836,38950,42997,48298]
  | 3 => [
  11340,15120,18144,20007,22680,23760,24192,35640,36288,37260,40014,43092,
  47520,50274,54432,55404,55890,60021,64638,71280,72576,73872,80028,80919,
  81648,96768,98496,103680,106704,106920,108864,110124,110376,111780,112320,120960,
  121716,127008,132840,134136,138510,139104,142560,315514,365332,500707,1087408]
  | 4 => [
  102060,204120,272160,360126,408240,503010,540189,641520,653184,720252,962280,1006020,
  1080378,1163484,1283040,18526159,30447424]
  | 5 => [
  2755620,7348320,9723402,12964536,13581270]
  | 6 => [
  74401740]
  | _ => []

end A389364Certificate
namespace A389364Certificate

theorem value_lt_pow {x : ℕ} (_hx : 0<x) : x<10^(digits x) := by
  exact Nat.lt_base_pow_length_digits (b:=10) (m:=x) (by decide)

theorem root_iff {r : ℕ} : r∈roots ↔ 10≤r ∧ r<100 ∧ ds r=10 := by
  constructor
  · intro hr
    have h : roots.all (fun x => decide (10≤x ∧ x<100 ∧ ds x=10))=true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h r hr)
  · rintro ⟨lo,hi,sum⟩
    have h : ∀ j : Fin 100, 10≤j.val → ds j.val=10 → j.val∈roots := by decide +kernel
    exact h ⟨r,hi⟩ lo sum

theorem walk_pos {A : ℕ → Prop} {r k x : ℕ} (h : Walk A r k x) (hr : 0<r) : 0<x := by
  induction h with
  | start => exact hr
  | step _ hp _ _ ih => positivity

theorem walk_append {A : ℕ → Prop} {r k x j z : ℕ}
    (h : Walk A r k x) (g : Walk A x j z) : Walk A r (k+j) z := by
  induction g with
  | start => simpa using h
  | step _ hp ha hs ih => simpa [Nat.add_assoc] using Walk.step ih hp ha hs


/-- Evaluate a supplied upper bound on the number of digits. -/
def digitFuel : ℕ → ℕ → ℕ
  | 0,_ => 0
  | f+1,x => x%10+digitFuel f (x/10)

def edgeCheck (k y s : ℕ) : Bool :=
  decide (2 ≤ s ∧ s≠10 ∧ small (s*y) (k+1) ∧ digitFuel (k+5) (s*y)=s →
    s*y∈layer (k+1))

def layerCheck (k : ℕ) : Bool := (layer k).all fun y =>
  (List.range (9*(k+5)+1)).all (edgeCheck k y)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
theorem layer_checked (k : ℕ) : layerCheck k=true := by
  obtain hk|hk := lt_or_ge k 7
  · interval_cases k <;> decide +kernel
  · have eq : layer k=[] := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_comm]
      rfl
    simp [layerCheck,eq]

private theorem sum_mod (x : ℕ) : ds x=x%10+ds (x/10) := by
  by_cases h : x=0
  · subst x;simp [ds]
  · simp only [ds,Nat.digits_eq_cons_digits_div (by decide : 1<(10:ℕ)) h,List.sum_cons]

private theorem fuel_sum {f x : ℕ} (h : x<10^f) : digitFuel f x=ds x := by
  induction f generalizing x with
  | zero =>
    have : x=0 := by simpa using h
    subst x;simp [ds,digitFuel]
  | succ f ih =>
    rw [pow_succ] at h
    rw [digitFuel,sum_mod,ih (by omega : x/10<10^f)]

private theorem sum_bound {f x : ℕ} (h : x<10^f) : ds x ≤ 9*f := by
  induction f generalizing x with
  | zero =>
    have : x=0 := by simpa using h
    subst x;simp [ds]
  | succ f ih =>
    rw [pow_succ] at h
    have := ih (by omega : x/10<10^f)
    rw [sum_mod];omega

private theorem size_small {x k : ℕ} (h : small x (k+1)) : x<10^(k+5) := by
  have cap : x<5000*10^(k+1) := by
    unfold small at h;split_ifs at h <;> omega
  rw [pow_add] at cap ⊢
  norm_num at *;omega

private theorem next_row {k y s : ℕ} (hy : y∈layer k) (hs : 2 ≤ s) (ht : clean s)
    (he : ds (s*y)=s) (sm : small (s*y) (k+1)) : s*y∈layer (k+1) := by
  have bound := size_small sm
  have lim := sum_bound bound
  have cs := List.all_eq_true.mp (layer_checked k) y hy
  have ck := List.all_eq_true.mp cs s (List.mem_range.mpr (by omega : s<9*(k+5)+1))
  exact of_decide_eq_true ck ⟨hs,ht,sm,(fuel_sum bound).trans he⟩

private theorem reachable {r k x j z : ℕ} (hr : r∈roots) (h : Walk clean r k x)
    (after : Walk clean x j z) (bound : z<10^(k+j+2)) : x∈layer k := by
  induction h generalizing j z with
  | start => exact hr
  | @step k y s prev hs ht eq ih =>
    have yPos := walk_pos prev (by have := (root_iff.mp hr).1;omega)
    have hPos : 0<s*y := by positivity
    have sm := viable hPos after bound
    have one : Walk clean y 1 (s*y) := Walk.step Walk.start hs ht eq
    have whole := walk_append one after
    have pred := ih whole (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using bound)
    exact next_row pred hs ht eq sm

open OMA.S_oeis_a389364

private theorem last_in_layers (k n : ℕ) (hmem : n ∈ layer k)
    (hlen : digits n = k + 2) (hbound : 9723402 ≤ n) :
    n = 9723402 ∨ n = 74401740 := by
  have finite : ∀ j : Fin 7, (layer j.val).all (fun a =>
      decide (digits a = j.val + 2 → 9723402 ≤ a → a = 9723402 ∨ a = 74401740)) = true := by
    decide +kernel
  by_cases hk : k < 7
  · exact of_decide_eq_true (List.all_eq_true.mp (finite ⟨k, hk⟩) n hmem) hlen hbound
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7 ≤ k)
    rw [Nat.add_comm, show layer (a + 7) = [] by rfl] at hmem
    simp at hmem

private theorem clean_walk_of_chain {k n : ℕ} (hc : Chain k n)
    (noTen : ∀ i < k, digitSum ((fun t => t / digitSum t)^[i] n) ≠ 10) :
    ∃ r ∈ roots, Walk clean r k n := by
  induction hc with
  | stop hr =>
    exact ⟨_, root_iff.mpr ⟨hr.1, hr.2.1, hr.2.2.1⟩, Walk.start⟩
  | @step k x y ht hd hxy ih =>
    have first : digitSum x ≠ 10 := by simpa using noTen 0 (by omega)
    have hdiv := congrArg (fun t => t / digitSum x) hxy
    have hnext : x / digitSum x = y := by
      simpa [Nat.mul_div_cancel_left _ (show 0 < digitSum x by omega)] using hdiv
    have tail : ∀ i < k, digitSum ((fun t => t / digitSum t)^[i] y) ≠ 10 := by
      intro i hi
      have h := noTen (i + 1) (by omega)
      rw [Function.iterate_succ_apply] at h
      change digitSum ((fun t => t / digitSum t)^[i] (x / digitSum x)) ≠ 10 at h
      rwa [hnext] at h
    obtain ⟨r, hr, walk⟩ := ih tail
    have hsum : ds (digitSum x * y) = digitSum x := by rw [← hxy]; rfl
    refine ⟨r, hr, ?_⟩
    simpa only [← hxy] using (Walk.step walk hd first hsum)

end A389364Certificate

private theorem no_ten_step_classification : OMA.R_oeis_a389364_R1.H2 := by
  intro k n hk hc hlen hbound noTen
  obtain ⟨r, hr, walk⟩ := A389364Certificate.clean_walk_of_chain hc noTen
  have hlt : n < 10 ^ (k + 0 + 2) := by
    simpa [A389364Certificate.digits, hlen] using
      A389364Certificate.value_lt_pow (x := n) (by omega)
  exact A389364Certificate.last_in_layers k n
    (A389364Certificate.reachable hr walk A389364Certificate.Walk.start hlt) hlen hbound

/-! The two claimed new terms have short explicit Harshad chains. Removing the
last zero of the larger one leads to the terminal value 14, of digit sum five. -/

open OMA.S_oeis_a389364

private theorem first_member : Member 9723402 := by
  refine ⟨5, by decide, ?_, by decide⟩
  apply Chain.step (y := 360126) _ (by decide) (by decide)
  apply Chain.step (y := 20007) _ (by decide) (by decide)
  apply Chain.step (y := 2223) _ (by decide) (by decide)
  apply Chain.step (y := 247) _ (by decide) (by decide)
  apply Chain.step (y := 19) _ (by decide) (by decide)
  exact Chain.stop (by unfold Terminal; decide)

private theorem last_member : Member 74401740 := by
  refine ⟨6, by decide, ?_, by decide⟩
  apply Chain.step (y := 2755620) _ (by decide) (by decide)
  apply Chain.step (y := 102060) _ (by decide) (by decide)
  apply Chain.step (y := 11340) _ (by decide) (by decide)
  apply Chain.step (y := 1260) _ (by decide) (by decide)
  apply Chain.step (y := 140) _ (by decide) (by decide)
  apply Chain.step (y := 28) _ (by decide) (by decide)
  exact Chain.stop (by unfold Terminal; decide)

private theorem chain_end {k n : ℕ} (h : Chain k n) :
    Terminal ((fun t => t / digitSum t)^[k] n) := by
  induction h with
  | stop hr => simpa using hr
  | @step k x y _ hd hxy ih =>
    have he := congrArg (fun t => t / digitSum x) hxy
    have hnext : x / digitSum x = y := by
      simpa [Nat.mul_div_cancel_left _ (show 0 < digitSum x by omega)] using he
    rw [Function.iterate_succ_apply]
    change Terminal ((fun t => t / digitSum t)^[k] (x / digitSum x))
    rwa [hnext]

private theorem last_without_zero : ¬ Member 7440174 := by
  rintro ⟨k, _, h, hl⟩
  have len : (Nat.digits 10 7440174).length = 7 := by decide
  obtain rfl : k = 5 := by omega
  have hend := chain_end h
  have val : (fun t => t / digitSum t)^[5] 7440174 = 14 := by decide
  rw [val] at hend
  exact (by decide : digitSum 14 ≠ 10) hend.2.2.1

private theorem new_endpoints : OMA.R_oeis_a389364_R1.H3 := by
  constructor
  · refine ⟨first_member, ?_⟩
    rintro ⟨m, e, _, _, he, hm⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
    have hd : 10 ∣ 9723402 := ⟨10 ^ j * m, by simpa [pow_succ', Nat.mul_assoc] using hm⟩
    exact (by decide : ¬10 ∣ 9723402) hd
  · refine ⟨last_member, ?_⟩
    rintro ⟨m, e, _, hmem, he, hm⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
    cases j with
    | zero =>
      simp at hm
      obtain rfl : m = 7440174 := by omega
      exact last_without_zero hmem
    | succ j =>
      have hd : 100 ∣ 74401740 := ⟨10 ^ j * m, by simpa [pow_succ', ← Nat.mul_assoc] using hm⟩
      exact (by decide : ¬100 ∣ 74401740) hd

theorem OMA.solution : (∀ n : ℕ, 9723402 ≤ n → (OMA.S_oeis_a389364.NewTerm n ↔ n = 9723402 ∨ n = 74401740)) := 
  OMA.R_oeis_a389364_R1.main digit_sum_ten_step no_ten_step_classification new_endpoints
