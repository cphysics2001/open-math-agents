import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
The powers-of-two subsequence in https://oeis.org/A070961 attains the
largest possible count. In particular its ratios tend to one.
-/
namespace A070961

/-- Number of positive integers up to n whose number of prime factors,
counted with multiplicity, differs from that of n. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun k => k.primeFactorsList.length ≠ n.primeFactorsList.length).card

private theorem pow_le_prod (l : List ℕ) (h : ∀ x ∈ l, 2 ≤ x) :
    2 ^ l.length ≤ l.prod := by
  induction l with
  | nil => exact Nat.le_refl 1
  | cons x xs ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h x (.head _)) (ih fun y hy => h y (.tail _ hy))

theorem powers_of_two (m : ℕ) : a (2 ^ m) = 2 ^ m - 1 := by
  unfold a
  have hlen : (2 ^ m).primeFactorsList.length = m := by
    simp [Nat.prime_two.primeFactorsList_pow]
  have hset : ((Finset.Icc 1 (2 ^ m)).filter fun k =>
      k.primeFactorsList.length ≠ (2 ^ m).primeFactorsList.length) = Finset.Ico 1 (2 ^ m) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hk, hle⟩, hne⟩
      exact ⟨hk, lt_of_le_of_ne hle fun heq => hne (heq ▸ rfl)⟩
    · rintro ⟨hk, hlt⟩
      refine ⟨⟨hk, hlt.le⟩, fun heq => ?_⟩
      have hb := pow_le_prod k.primeFactorsList fun p hp =>
        (Nat.prime_of_mem_primeFactorsList hp).two_le
      rw [Nat.prod_primeFactorsList (by omega), heq, hlen] at hb
      exact (Nat.not_le_of_lt hlt) hb
  rw [hset, Nat.card_Ico]

open Filter
open scoped Topology

noncomputable def ratio (n : ℕ) : ℝ := (a n : ℝ) / n

private theorem bounds (n : ℕ) : 0 ≤ ratio n ∧ ratio n ≤ 1 := by
  unfold ratio
  constructor
  · positivity
  · rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · apply (div_le_one (by exact_mod_cast hn)).mpr
      exact_mod_cast (show a n ≤ n by
        unfold a
        apply le_trans (Finset.card_filter_le _ _)
        simp)

theorem ratio_limsup : limsup ratio atTop = 1 := by
  have hp : Tendsto (fun m : ℕ => (2 : ℕ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hg : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hlim : Tendsto (ratio ∘ fun m : ℕ => 2 ^ m) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub hg
    rw [sub_zero] at h
    refine h.congr fun m => ?_
    change 1 - ((2 : ℝ) ^ m)⁻¹ = (a (2 ^ m) : ℝ) / (2 ^ m : ℕ)
    rw [powers_of_two, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]
    push_cast
    field_simp
  apply le_antisymm
  · exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n => (bounds n).1)
        (Eventually.of_forall fun n => (bounds n).2)
  · rw [← hlim.limsup_eq]
    exact hp.limsup_comp_le_limsup
      (isCoboundedUnder_le_of_le _ fun n => (bounds n).1)
      ⟨1, eventually_map.mpr (Eventually.of_forall fun n => (bounds n).2)⟩

end A070961
