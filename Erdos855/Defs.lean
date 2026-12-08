module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Erdős Problem 855: definitions

`Real.logIntegralTwo` and `Real.logIntegral` are copied from Google DeepMind's Formal Conjectures
project (Apache-2.0), `FormalConjecturesForMathlib/Analysis/SpecialFunctions/LogIntegral.lean`.

`Schoenfeld.PiBound` and `Schoenfeld.SchoenfeldPi` are copied from
`conjectures/schoenfeld-rh/Schoenfeld/Statement.lean` in
https://github.com/senamakel/conjectures-lean (commit f34a548), where `SchoenfeldPi` is proved
from `RiemannHypothesis`. They state Schoenfeld's Corollary 1 (Math. Comp. 30 (1976), 337–360):
under RH, `|π(x) − li(x)| < √x log x / (8π)` for `x ≥ 2657`.
-/

@[expose] public section

namespace Real

/-- Cauchy principal value
$\operatorname{li}(2) = \int_0^1 \left(\frac{1}{\log(1 + u)} + \frac{1}{\log(1 - u)}\right) du$. -/
noncomputable def logIntegralTwo : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1, (1 / Real.log (1 + u) + 1 / Real.log (1 - u))

/-- Principal-value logarithmic integral
$\operatorname{li}(x) = \operatorname{li}(2) + \int_2^x \frac{dt}{\log t}$. -/
noncomputable def logIntegral (x : ℝ) : ℝ :=
  logIntegralTwo + ∫ t in (2 : ℝ)..x, 1 / Real.log t

end Real

namespace Schoenfeld

/-- `|π(x) − li(x)| < C √x log x` for all real `x ≥ x₀`, with `π(x) = π(⌊x⌋)` and the
principal-value `li`. -/
def PiBound (C x₀ : ℝ) : Prop :=
  ∀ x : ℝ, x₀ ≤ x →
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - Real.logIntegral x| < C * (√x * Real.log x)

/-- Schoenfeld's Corollary 1: `|π(x) − li(x)| < √x log x / (8π)` for `x ≥ 2657`. -/
def SchoenfeldPi : Prop := PiBound (1 / (8 * Real.pi)) 2657

end Schoenfeld
