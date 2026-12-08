# Erdős Problem 855: the RH variants, from Schoenfeld's bound

[Erdős Problem 855](https://www.erdosproblems.com/855) asks whether
`π(x + y) ≤ π(x) + π(y)` for all large `x, y`. It is open and **is not proved here.**

This repository proves in Lean 4, with only the axioms `propext`, `Classical.choice` and
`Quot.sound`, the two consequences of the Riemann Hypothesis found by Chahal, Elma, Fellini,
Vatwani and Vo ([arXiv:2503.02766](https://arxiv.org/abs/2503.02766), Corollaries 1.2 and
1.5), in the form stated by Formal Conjectures PR #8223, with RH replaced by Schoenfeld's bound
`SchoenfeldPi : |π(x) − li x| < √x log x / (8π)` for `x ≥ 2657`:

```lean
theorem Erdos855.erdos_855_variants_riemann_hypothesis_of_schoenfeld
    (hS : Schoenfeld.SchoenfeldPi) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ,
      (2 + ε) * Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) ≤ y → y ≤ x →
        π (x + y) ≤ π x + π y

theorem Erdos855.erdos_855_variants_riemann_hypothesis_exceptions_of_schoenfeld
    (hS : Schoenfeld.SchoenfeldPi) :
    (fun X : ℕ => ((((Finset.Icc 2 X ×ˢ Finset.Icc 2 X).filter fun p : ℕ × ℕ =>
        p.2 ≤ p.1 ∧ π p.1 + π p.2 < π (p.1 + p.2)).card : ℕ) : ℝ)) =O[atTop]
      fun X : ℕ => (X : ℝ) ^ (3 / 2 : ℝ) * Real.log X ^ 2
```

`Erdos855.lt_of_piBound` and `Erdos855.exceptions_of_piBound` prove the same for any bound
`|π(x) − li x| < C √x log x` (`x ≥ x₀`, `C > 0`), with threshold `(2 + ε) C √x (log x)²`.

## The chain to an unconditional result

* RH ⇒ `SchoenfeldPi`: Schoenfeld 1976, Corollary 1; proved in Lean as
  `Schoenfeld.schoenfeldPi_of_RH` in senamakel/conjectures-lean (`conjectures/schoenfeld-rh`,
  Lean v4.36.0). Its finite-range checks use `native_decide`, so that step is not
  standard-axioms only. `SchoenfeldPi` here is copied verbatim from that project.
* RH: L. Alpöge's Lean proof (2026), certified by the Lean FRO and the Mathlib Initiative;
  readable edition at leanprover-community/riemann-hypothesis.

The three pieces are on different Lean versions and are not linked in one build here.

## Layout

* `Challenge.lean`: definitions and the two statements, imports only Mathlib.
* `Solution.lean`: the same theorems, proved in `Erdos855/`.
* `Erdos855/LogIntegral.lean`: bounds on `∫ dt/log t`, `li 2 ≥ 0`.
* `Erdos855/Core.lean`: the analytic inequality, split on `log y ≤ (1/2 + ε/40) log x`.
* `Erdos855/Main.lean`: the eventual statement from any `PiBound C x₀`.
* `Erdos855/Exceptions.lean`: the `O(X^{3/2} (log X)²)` count.
* `research/Audit.lean`: `#print axioms`.

Build: `lake build`, then `lake env lean research/Audit.lean`.

Credit: the corollaries are CEFVV25's; RH ⇒ `SchoenfeldPi` is Schoenfeld's, formalized in
conjectures-lean; RH in Lean is Alpöge's. `Real.logIntegral` is from Formal Conjectures.
Apache-2.0.
