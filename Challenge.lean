import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Erdős Problem 855, RH variants: statements

This is the surface a reader should audit. It imports only Mathlib.

[erdosproblems.com/855](https://www.erdosproblems.com/855) asks whether
`π(x + y) ≤ π x + π y` for all large `x, y`. That problem is open, and **it is not proved
here.** Chahal, Elma, Fellini, Vatwani and Vo (arXiv:2503.02766, Corollaries 1.2 and 1.5)
proved two consequences of the Riemann Hypothesis, which google-deepmind/formal-conjectures
PR #8223 states as `erdos_855.variants.riemann_hypothesis` and
`erdos_855.variants.riemann_hypothesis_exceptions`. The two theorems below are those
statements, with Mathlib's `RiemannHypothesis` as the only hypothesis.
-/

open Asymptotics Filter
open scoped Nat.Prime

namespace Erdos855

/-- CEFVV25, Corollary 1.2, from RH. -/
theorem erdos_855.variants.riemann_hypothesis (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ,
      (2 + ε) * Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) ≤ y → y ≤ x →
        π (x + y) ≤ π x + π y := by
  sorry

/-- CEFVV25, Corollary 1.5, from RH. -/
theorem erdos_855.variants.riemann_hypothesis_exceptions (hRH : RiemannHypothesis) :
    (fun X : ℕ => ((((Finset.Icc 2 X ×ˢ Finset.Icc 2 X).filter fun p : ℕ × ℕ =>
        p.2 ≤ p.1 ∧ π p.1 + π p.2 < π (p.1 + p.2)).card : ℕ) : ℝ)) =O[atTop]
      fun X : ℕ => (X : ℝ) ^ (3 / 2 : ℝ) * Real.log X ^ 2 := by
  sorry

end Erdos855
