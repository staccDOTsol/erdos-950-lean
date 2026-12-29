> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# erdos-950-lean

Zero-import Lean 4.37.1 formalization of exact identities and bounds for the de Bruijn-Erdos-Turan function in Erdos Problem #950:

$$f(n) = \sum_{p < n,\, p\text{ prime}} \frac{1}{n - p}.$$

## Context

In `FormalConjectures/ErdosProblems/950.lean`, the main asymptotic questions ($\liminf f(n) = 1$, $\limsup f(n) = \infty$, $f(n) = o(\log\log n)$, and $\sum_{p<x} f(p)^2 \sim \pi(x)$) remain open, and issue `#9191` tracks the status of the second moment $\sum_{n < x} f(n)^2 \sim x$.

## Formalized Results (`Erdos950.lean`)

- **Toolchain:** Lean `4.37.1` (`-DautoImplicit=false`), zero imports (pure Lean core; no Mathlib or `Std`).
- **Exact Rationals:** Self-contained unreduced rational type `Q` (`num : Int`, `den : Nat`, `0 < den`) built from scratch.
- **Axioms:** All `6/6` theorems depend strictly on `[propext, Classical.choice, Quot.sound]`. Zero `sorry`, zero custom axioms, zero `native_decide`.

Theorems:
1. `f_le_harmonic`: `f n <= H n` for all `n`.
2. `f_ge_inv_gap`: `1 / (n - p) <= f n` for every prime `p < n`.
3. `f_succ_prime_ge_one`: `1 <= f (p + 1)` for every prime `p`.
4. `erdos950_first_moment`: exact double-sum identity `sum_{n < x} f(n) == sum_{p < x} H(x - 1 - p)` for all `x`.
5. `pair_telescoping`: exact partial-fraction telescoping identity `d * sum_{k=1}^{M} 1/(k*(k+d)) + H(M+d) == H M + H d` for all `d >= 1, M >= 0` (the exact algebraic kernel of the second-moment off-diagonal sum).
6. `erdos950_f_small`: exact values `f 3 == 1`, `f 4 == 3/2`, `f 5 == 5/6 < 1`, `f 6 == 19/12`, `f 7 == 19/20`, `f 8 == 17/10`.

Note: header docstring line 11 of `Erdos950.lean` writes `f n <= H (n - 2)`; the proved theorem `f_le_harmonic` states `f n <= H n` for all `n`.

## Verify Locally

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos950.lean
sha256sum -c SHA256SUMS.txt
```

## License

MIT. Author: [@staccoverflow](https://x.com/staccoverflow).
