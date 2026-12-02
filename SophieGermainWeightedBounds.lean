import TripleBV

/-! The two established estimates for the same weighted window.
This verifier uses the archived sg_direct_distribution project. -/

open SophieGermain

namespace SophieGermainWeightedBounds

theorem bounds (v : (X : ℕ) → Window X) (j : ℕ) (hv : InverseLogWindows v j)
    {Q c : ℕ} (hQ : 0 < Q) (he : 2 ∣ Q) (hc : c.Coprime Q)
    (hcl : c < Q) (had : (2*c+1).Coprime Q) :
    Lower (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).W)
        (381746708998904 / 10^15) ∧
    Upper (fun X => scale (v X) Q) (fun X => (counts (v X) Q c).Ew)
        (314/57) :=
  ⟨SGTripleDistribution.original_W_window_lower v j hv hQ he hc hcl had,
    (SGDirectRosser.original_weighted_window_upper v j hv hQ he hc hcl had).2⟩

theorem genuine_count {X Q c : ℕ} (v : Window X) :
    (counts v Q c).W - (counts v Q c).Ew = ((counts v Q c).prime : ℝ) := by
  simp [Counts.W]

#print axioms bounds
#print axioms genuine_count

end SophieGermainWeightedBounds
