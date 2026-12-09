import Erdos855RH.Exceptions
import Erdos855RH.PiAsymp

/-!
# Erdős Problem 855: the two RH variants, from the Riemann Hypothesis

The statements are those of `erdos_855.variants.riemann_hypothesis` and
`erdos_855.variants.riemann_hypothesis_exceptions` in google-deepmind/formal-conjectures
PR #8223 (Chahal, Elma, Fellini, Vatwani and Vo, arXiv:2503.02766, Corollaries 1.2 and 1.5),
with Mathlib's `RiemannHypothesis` as the only hypothesis.

The proof uses `Erdos855RH.piBound_asymp`: under RH, for every `δ > 0`,
`|π(x) − li x| < (1 + δ) √x log x/(8π)` for all large `x`. That bound comes from Schoenfeld's
analytic argument as formalized in senamakel/conjectures-lean (`conjectures/schoenfeld-rh`)
and needs none of that project's `native_decide` certificates.
-/

open Asymptotics Filter
open scoped Nat.Prime

namespace Erdos855

/-- CEFVV25, Corollary 1.2, from RH. -/
theorem erdos_855.variants.riemann_hypothesis (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ,
      (2 + ε) * Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) ≤ y → y ≤ x →
        π (x + y) ≤ π x + π y := by
  -- reduce to `ε ≤ 1`
  set ε₁ := min ε 1 with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε one_pos
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  obtain ⟨x₀, hπ⟩ := Erdos855RH.piBound_asymp hRH (δ := ε₁ / 8) (by positivity)
  have hC : 0 < (1 + ε₁ / 8) / (8 * Real.pi) := by positivity
  filter_upwards [lt_of_piBound hC hπ (ε := ε₁ / 4) (by positivity)] with x hx y hy hyx
  refine (hx y ?_ hyx).le
  have hpi := Real.pi_pos
  have hA : 0 ≤ Real.sqrt x * Real.log x ^ 2 := by positivity
  have hk : (2 + ε₁ / 4) * (1 + ε₁ / 8) ≤ 2 + ε := by nlinarith
  calc (2 + ε₁ / 4) * ((1 + ε₁ / 8) / (8 * Real.pi)) * (√(x : ℝ) * Real.log x ^ 2)
      = (2 + ε₁ / 4) * (1 + ε₁ / 8) * (Real.sqrt x * Real.log x ^ 2) / (8 * Real.pi) := by ring
    _ ≤ (2 + ε) * (Real.sqrt x * Real.log x ^ 2) / (8 * Real.pi) := by
        gcongr
    _ = (2 + ε) * Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) := by ring
    _ ≤ (y : ℝ) := hy

/-- CEFVV25, Corollary 1.5, from RH. -/
theorem erdos_855.variants.riemann_hypothesis_exceptions (hRH : RiemannHypothesis) :
    (fun X : ℕ => ((((Finset.Icc 2 X ×ˢ Finset.Icc 2 X).filter fun p : ℕ × ℕ =>
        p.2 ≤ p.1 ∧ π p.1 + π p.2 < π (p.1 + p.2)).card : ℕ) : ℝ)) =O[atTop]
      fun X : ℕ => (X : ℝ) ^ (3 / 2 : ℝ) * Real.log X ^ 2 := by
  obtain ⟨x₀, hπ⟩ := Erdos855RH.piBound_asymp hRH (δ := 1) one_pos
  exact exceptions_of_piBound (by positivity) hπ

end Erdos855
