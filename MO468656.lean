import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# Pattern counts when two bits are exchanged

For MathOverflow 468656, https://mathoverflow.net/questions/468656.
The natural application takes the permutation to be the cyclic successor.
The bounds below hold for every permutation, even with short cycles.

The probabilistic consequence can be derived as follows. Write m = min(k,n-k).
Reveal an ordered sample of the m positions of the less frequent bit. Given a
prefix, couple completions for two possible next positions by exchanging those
two labels. This bijection preserves the uniform distribution. The final sets
of ones are identical or differ by an exchange. Applying `gain` in both
directions shows that the conditional means for the next draw lie in an
interval of length L = 2 for the 11 count, or L = 3 for the 011 count.
The Doob martingale for either count Z therefore has conditional centered
increments with moment generating function at most exp(λ² L²/8), by
Hoeffding's lemma. Iteration over m draws and Markov's inequality with
λ = 4t/(m L²) give P(Z - E[Z] ≥ t) ≤ exp(-2t²/(m L²)) for t ≥ 0 and m > 0.
When m = 0 the counts are deterministic. The Lean theorem below proves the
combinatorial bound used in this argument.
-/

namespace MO468656

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairs (σ : ι ≃ ι) (s : Finset ι) : Finset ι :=
  Finset.univ.filter fun x => x ∈ s ∧ σ x ∈ s

def triples (σ : ι ≃ ι) (s : Finset ι) : Finset ι :=
  Finset.univ.filter fun x => x ∉ s ∧ σ x ∈ s ∧ σ (σ x) ∈ s

/-- At most two new 11 patterns and three new 011 patterns can be created
when the only possible addition is v and the only possible removal is u. -/
theorem gain (σ : ι ≃ ι) (s t : Finset ι) (u v : ι)
    (add : ∀ x ∈ t, x ∉ s → x = v) (drop : ∀ x ∈ s, x ∉ t → x = u) :
    (pairs σ t).card ≤ (pairs σ s).card + 2 ∧
    (triples σ t).card ≤ (triples σ s).card + 3 := by
  have pre (x : ι) (h : σ x = v) : x = σ.symm v := by
    rw [← h, σ.symm_apply_apply]
  have pre₂ (x : ι) (h : σ (σ x) = v) : x = σ.symm (σ.symm v) := by
    rw [← h, σ.symm_apply_apply, σ.symm_apply_apply]
  constructor
  · have sub : pairs σ t ⊆ insert v (insert (σ.symm v) (pairs σ s)) := by
      intro x hx
      obtain ⟨hx₀, hx₁⟩ := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_insert]
      by_cases h₀ : x ∈ s
      · by_cases h₁ : σ x ∈ s
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀, h₁⟩))
        · exact Or.inr (Or.inl (pre x (add _ hx₁ h₁)))
      · exact Or.inl (add x hx₀ h₀)
    exact (Finset.card_le_card sub).trans (by
      have h := Finset.card_insert_le v (insert (σ.symm v) (pairs σ s))
      have h' := Finset.card_insert_le (σ.symm v) (pairs σ s)
      omega)
  · have sub : triples σ t ⊆
        insert u (insert (σ.symm v) (insert (σ.symm (σ.symm v)) (triples σ s))) := by
      intro x hx
      obtain ⟨hx₀, hx₁, hx₂⟩ := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_insert]
      by_cases h₀ : x ∈ s
      · exact Or.inl (drop x h₀ hx₀)
      · by_cases h₁ : σ x ∈ s
        · by_cases h₂ : σ (σ x) ∈ s
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀, h₁, h₂⟩)))
          · exact Or.inr (Or.inr (Or.inl (pre₂ x (add _ hx₂ h₂))))
        · exact Or.inr (Or.inl (pre x (add _ hx₁ h₁)))
    exact (Finset.card_le_card sub).trans (by
      have h := Finset.card_insert_le u
        (insert (σ.symm v) (insert (σ.symm (σ.symm v)) (triples σ s)))
      have h' := Finset.card_insert_le (σ.symm v) (insert (σ.symm (σ.symm v)) (triples σ s))
      have h'' := Finset.card_insert_le (σ.symm (σ.symm v)) (triples σ s)
      omega)

end MO468656
