module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Erdős Problem 855, RH variants: statements

This is the surface a reader should audit. It imports only Mathlib.

[erdosproblems.com/855](https://www.erdosproblems.com/855) asks whether
`π(x + y) ≤ π x + π y` for all large `x, y`. That problem is open, and **it is not proved
here.**  Chahal, Elma, Fellini, Vatwani and Vo (arXiv:2503.02766, Corollaries 1.2 and 1.5)
proved two consequences of the Riemann Hypothesis, which google-deepmind/formal-conjectures
PR #8223 states as `erdos_855.variants.riemann_hypothesis` and
`erdos_855.variants.riemann_hypothesis_exceptions`.

The two theorems below are those statements with the hypothesis `RiemannHypothesis` replaced by
`Schoenfeld.SchoenfeldPi`: `|π(x) - li x| < √x log x / (8π)` for `x ≥ 2657`.
Schoenfeld (Math. Comp. 30 (1976), Cor. 1) proved that RH implies this bound.  Together with a
Lean proof of `RiemannHypothesis → SchoenfeldPi` and Alpöge's Lean proof of
`RiemannHypothesis`, they give the two corollaries unconditionally.
-/

@[expose] public section

open Asymptotics Filter
open scoped Nat.Prime

namespace Real

/-- `li 2 = ∫₀² dt/log t` (principal value), written as an absolutely convergent integral. -/
noncomputable def logIntegralTwo : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1, (1 / Real.log (1 + u) + 1 / Real.log (1 - u))

/-- The logarithmic integral `li x = li 2 + ∫₂ˣ dt/log t`. -/
noncomputable def logIntegral (x : ℝ) : ℝ :=
  logIntegralTwo + ∫ t in (2 : ℝ)..x, 1 / Real.log t

end Real

namespace Schoenfeld

/-- `|π(x) - li x| < C √x log x` for all `x ≥ x₀`. -/
def PiBound (C x₀ : ℝ) : Prop :=
  ∀ x : ℝ, x₀ ≤ x →
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - Real.logIntegral x| < C * (√x * Real.log x)

/-- Schoenfeld's RH-conditional bound (1976, Corollary 1). -/
def SchoenfeldPi : Prop := PiBound (1 / (8 * Real.pi)) 2657

end Schoenfeld

namespace Erdos855

/-- CEFVV25 Corollary 1.2, from Schoenfeld's bound. -/
theorem erdos_855_variants_riemann_hypothesis_of_schoenfeld (hS : Schoenfeld.SchoenfeldPi)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ,
      (2 + ε) * Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) ≤ y → y ≤ x →
        π (x + y) ≤ π x + π y := by
  sorry

/-- CEFVV25 Corollary 1.5, from Schoenfeld's bound. -/
theorem erdos_855_variants_riemann_hypothesis_exceptions_of_schoenfeld
    (hS : Schoenfeld.SchoenfeldPi) :
    (fun X : ℕ => ((((Finset.Icc 2 X ×ˢ Finset.Icc 2 X).filter fun p : ℕ × ℕ =>
        p.2 ≤ p.1 ∧ π p.1 + π p.2 < π (p.1 + p.2)).card : ℕ) : ℝ)) =O[atTop]
      fun X : ℕ => (X : ℝ) ^ (3 / 2 : ℝ) * Real.log X ^ 2 := by
  sorry

end Erdos855
