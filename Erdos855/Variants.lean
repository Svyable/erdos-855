module

public import Erdos855.Exceptions

/-!
# The two RH variants of Erdős 855, from Schoenfeld's bound

Statements as in google-deepmind/formal-conjectures PR #8223
(`erdos_855.variants.riemann_hypothesis` and `..._exceptions`), with the hypothesis
`RiemannHypothesis` replaced by `Schoenfeld.SchoenfeldPi`.  Schoenfeld (1976, Cor. 1)
proved `RiemannHypothesis → SchoenfeldPi`; Alpöge's Lean development proves
`RiemannHypothesis`.
-/

@[expose] public section

open Asymptotics Filter
open scoped Nat.Prime

namespace Erdos855

theorem erdos_855_variants_riemann_hypothesis_of_schoenfeld (hS : Schoenfeld.SchoenfeldPi)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ,
      (2 + ε) * Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) ≤ y → y ≤ x →
        π (x + y) ≤ π x + π y := by
  filter_upwards [lt_of_piBound (by positivity) hS hε] with x hx y hy hyx
  refine (hx y ?_ hyx).le
  calc (2 + ε) * (1 / (8 * Real.pi)) * (√(x : ℝ) * Real.log x ^ 2)
      = (2 + ε) * Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) := by ring
    _ ≤ (y : ℝ) := hy

theorem erdos_855_variants_riemann_hypothesis_exceptions_of_schoenfeld
    (hS : Schoenfeld.SchoenfeldPi) :
    (fun X : ℕ => ((((Finset.Icc 2 X ×ˢ Finset.Icc 2 X).filter fun p : ℕ × ℕ =>
        p.2 ≤ p.1 ∧ π p.1 + π p.2 < π (p.1 + p.2)).card : ℕ) : ℝ)) =O[atTop]
      fun X : ℕ => (X : ℝ) ^ (3 / 2 : ℝ) * Real.log X ^ 2 :=
  exceptions_of_piBound (by positivity) hS

end Erdos855
