# Erdős Problem 855: the two RH variants, from the Riemann Hypothesis

Lean 4 proofs of `erdos_855.variants.riemann_hypothesis` and
`erdos_855.variants.riemann_hypothesis_exceptions` exactly as stated in
google-deepmind/formal-conjectures PR #8223 (Chahal, Elma, Fellini, Vatwani and Vo,
arXiv:2503.02766, Corollaries 1.2 and 1.5). Mathlib's `RiemannHypothesis` is the only
hypothesis. Erdős 855 itself is open and is not proved here.

```
'Erdos855.erdos_855.variants.riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos855.erdos_855.variants.riemann_hypothesis_exceptions' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry` outside `Challenge.lean`, and no `native_decide` anywhere in the dependency closure.

## How the chain goes

1. **Rosser's zero count** (Rosser 1941, Theorem 19): `RSBounds.Rosser1941.zero_count_bounds`,
   vendored in conjectures-lean `schoenfeld-rh/Vendor/Rosser`, proved without `native_decide`.
2. **Explicit formula for ψ under RH**: `Schoenfeld.psi_explicit`
   (`|ψ x − x| ≤ √x (log²x/(8π) − 0.2985 log x + 4.62)` for `x ≥ 10¹⁰`) and
   `Schoenfeld.psi_le_large`, from conjectures-lean.
3. **New here** (`Erdos855RH/PiAsymp.lean`): `theta_large`, `|θ x − x| < √x log²x/(8π)` for
   `x ≥ 10³⁰`, and `piBound_asymp`: for every `δ > 0`, eventually
   `|π(x) − li x| < (1 + δ) √x log x/(8π)`. Working at large `x` replaces the project's
   `native_decide` certificates (the sieve up to 10¹⁰ and the three finite ranges), which only
   matter for Schoenfeld's exact thresholds.
4. **New here** (`Core`, `Main`, `Exceptions`): any bound `|π − li| < C √x log x` gives
   `π(x+y) < π x + π y` for `(2+ε) C √x log²x ≤ y ≤ x`, and the `O(X^{3/2} log²X)` count of
   exceptional pairs. `Variants.lean` takes `C = (1+δ)/(8π)` with `δ` small.

## Build

`lean-toolchain` is `v4.36.0`. `lakefile.toml` pulls `conjectures/schoenfeld-rh` from
senamakel/conjectures-lean at `f34a548`, which pins Mathlib `fc4f59e`. A clean clone of
this repository, with that git dependency fetched (`lake-manifest.json` pins every package),
builds with `lake build`, and `lake env lean CheckAxioms.lean` prints the output above. Comparator was not run here (`comparator.json` is ready).

## License

GPL-3.0, matching conjectures-lean `schoenfeld-rh`, whose `theta_explicit` proof
`theta_large` adapts.
