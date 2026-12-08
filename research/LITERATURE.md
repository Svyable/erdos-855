# Literature and provenance

## The problem

[erdosproblems.com/855](https://www.erdosproblems.com/855) asks whether
`π(x + y) ≤ π(x) + π(y)` for all large `x, y` (the second Hardy–Littlewood conjecture in
Erdős's form). It is open. Hensley and Richards (1974) showed it is incompatible with the
prime k-tuples conjecture.

## The two variants proved here, from Schoenfeld's bound

B. Chahal, E. Elma, N. Fellini, A. Vatwani and D. N. T. Vo, *On the second Hardy–Littlewood
conjecture*, [arXiv:2503.02766](https://arxiv.org/abs/2503.02766) (2025):

* Corollary 1.2: under RH, for every `ε > 0` and all large `x`,
  `π(x + y) ≤ π(x) + π(y)` whenever `(2 + ε) √x (log x)² / (8π) ≤ y ≤ x`.
* Corollary 1.5: under RH, the number of pairs `2 ≤ y ≤ x ≤ X` with
  `π(x) + π(y) < π(x + y)` is `O(X^{3/2} (log X)²)`.

Formal Conjectures PR #8223 (open, approved, not merged as of 2026-12-08) states both as
`erdos_855.variants.riemann_hypothesis` and `erdos_855.variants.riemann_hypothesis_exceptions`.
`Challenge.lean` states the same conclusions with `RiemannHypothesis` replaced by
`Schoenfeld.SchoenfeldPi`.

The Lean proof here does not follow CEFVV25 line by line. It uses only the bound
`|π(u) − li u| < √u log u / (8π)` at `u = x, y, x + y`, the elementary bounds
`(b − a)/log b ≤ ∫_a^b dt/log t ≤ (b − a)/log a`, `li 2 ≥ 0`, and a split on whether
`log y ≤ (1/2 + ε/40) log x`. The exceptions count applies the first result with `ε = 1`.

## The chain to RH

1. L. Schoenfeld, *Sharper bounds for the Chebyshev functions θ(x) and ψ(x). II*,
   Math. Comp. 30 (1976), 337–360, Corollary 1: RH implies `SchoenfeldPi`.
2. senamakel/conjectures-lean (commit f34a548), `conjectures/schoenfeld-rh`:
   `Schoenfeld.schoenfeldPi_of_RH : RiemannHypothesis → SchoenfeldPi`, Lean v4.36.0.
   Its README says the finite-range checks and `psiCert` use `native_decide` (24 calls), so
   that step depends on `Lean.ofReduceBool` as well as the three standard axioms. Not built here.
3. L. Alpöge (2026), Lean proof of `RiemannHypothesis`, certified by the Lean FRO and the
   Mathlib Initiative on 2026-11-21 (standard axioms only per its certification page);
   readable edition at leanprover-community/riemann-hypothesis.

`Erdos855.Defs` copies `Real.logIntegralTwo` and `Real.logIntegral` from Formal Conjectures
(Apache-2.0), and `Schoenfeld.PiBound` / `Schoenfeld.SchoenfeldPi` verbatim from
conjectures-lean's `Schoenfeld/Statement.lean`, so step 2 plugs in without restating.
