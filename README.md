# Weighted sieve bounds for Sophie Germain pairs

For each prime input $p$ in a window inside $(X,2X]$, let its companion be $2p+1$. Write $N$ for the number of prime companions. The semiprime weight $E_w$ averages the counts of squarefree semiprime companions at two lower cutoffs on their smaller prime factor, $(4X+1)^{19/200}$ and $(4X+1)^{5/16}$. Set $W=N+E_w$.

The theorem **SophieGermainWeightedBounds.bounds** proves that for every positive ε and all sufficiently large windows in the given family,

$$
W ≥ (0.381746708998904-ε) B,\qquad E_w ≤ (314/57+ε) B.
$$

The input primes satisfy $p ≡ c$ modulo $Q$, where $Q$ is a fixed positive even modulus, $0≤c<Q$, and both $c$ and $2c+1$ are coprime to $Q$. The window length $h$ is bounded above and below by positive constant multiples of $X/(\log X)^j$ for a fixed nonnegative integer $j$. The scale is $B=(2C_2/J(Q))h/\log^2(4X+1)$, with $C_2$ the twin-prime constant and $J(Q)$ the number of admissible residue classes. The two coefficients permit $N=0$. Establishing a positive surplus on arbitrarily large windows remains open.

## Replaying the proof

With Git and elan installed, run from the directory containing this README:

```sh
lake exe cache get
lake build SophieGermainWeightedBounds
lake env lean SophieGermainWeightedBounds.lean
```

The toolchain file selects Lean 4.32.2. The manifest fixes Mathlib and ChenTheorem, including the Bombieri–Vinogradov input. The last command prints the axioms for `bounds` and `genuine_count`. Both use `propext`, `Classical.choice`, and `Quot.sound`.

The definitions of the window, scale, and counts appear in [SophieGermainBounds.lean](SophieGermainBounds.lean). The lower bound is `SGTripleDistribution.original_W_window_lower` in [TripleBV.lean](direct-distribution/TripleBV.lean). The upper bound is the second conclusion of `SGDirectRosser.original_weighted_window_upper` in [DirectDistribution.lean](direct-distribution/DirectDistribution.lean). The short [verification file](SophieGermainWeightedBounds.lean) combines them on the same windows.
