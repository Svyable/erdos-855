import Schoenfeld.PiSharp
import Erdos855RH.Rosser

/-!
# Schoenfeld's bound for `π − li` with constant `(1 + δ)/(8π)`, for large `x`, from RH

No computation: for `x ≥ 10³⁰` every ψ-value used is at a point `≥ 10¹⁰`, where
`Schoenfeld.psi_explicit` (RH and Rosser's zero count) applies, so the `native_decide`
certificate `PsiCert` (needed only on `[1500, 10¹⁰]`) is not used.
-/

namespace Erdos855RH

open Real Chebyshev Schoenfeld

/-- `|θ(x) − x| < √x log² x/(8π)` for `x ≥ 10³⁰`, from RH. -/
theorem theta_large (hRH : RiemannHypothesis) {x : ℝ} (hx : 10 ^ 30 ≤ x) :
    |θ x - x| < 1 / (8 * π) * (√x * Real.log x ^ 2) := by
  have hR := rosserZeroCount
  have hx0 : 0 ≤ x := by linarith
  have hψ := abs_le.mp (psi_explicit hRH hR (x := x) (by linarith))
  have h1 := theta_le_psi x
  have hCP := psi_sub_theta_le_psi_add_psi_add_psi x
  have h53 : ψ (x ^ (5 : ℝ)⁻¹) ≤ ψ (x ^ (3 : ℝ)⁻¹) :=
    psi_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  obtain ⟨a, ha0, hxa, h2, h3⟩ := twelfth_root hx0
  rw [h2, h3] at hCP
  rw [h3] at h53
  have hsx : √x = a ^ 6 := by
    rw [hxa, show a ^ 12 = (a ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have ha2 : 46.41 ≤ a ^ 2 := by
    by_contra hc; push Not at hc
    have : (a ^ 2) ^ 6 < 46.41 ^ 6 := pow_lt_pow_left₀ hc (by positivity) (by norm_num)
    rw [← pow_mul] at this; norm_num at this; linarith
  have ha4 : 10 ^ 10 ≤ a ^ 4 := by
    by_contra hc; push Not at hc
    have : (a ^ 4) ^ 3 < (10 ^ 10) ^ 3 := pow_lt_pow_left₀ hc (by positivity) (by norm_num)
    rw [← pow_mul] at this; norm_num at this; linarith
  have ha6 : 10 ^ 10 ≤ a ^ 6 := by
    have : a ^ 4 ≤ a ^ 6 := by
      have : a ^ 6 = a ^ 4 * a ^ 2 := by ring
      rw [this]; nlinarith [pow_nonneg ha0 4]
    linarith
  have hp6 : ψ (a ^ 6) ≤ 1.0026 * a ^ 6 := psi_le_large hRH hR ha6
  have hp4 : ψ (a ^ 4) ≤ 1.0026 * a ^ 4 := psi_le_large hRH hR ha4
  have hz : a ^ 4 ≤ 0.02155 * a ^ 6 := by
    have : a ^ 6 = a ^ 4 * a ^ 2 := by ring
    rw [this]; nlinarith [pow_nonneg ha0 4]
  have hD : ψ x - θ x ≤ 1.047 * √x := by rw [hsx]; linarith
  have hu : 19.4 ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 28 ≤ x by norm_num; linarith)
    rw [Real.log_pow] at h1; push_cast at h1
    linarith [log_two_bounds.1]
  have hs0 : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hneg : √x * (- 0.2985 * Real.log x + 5.667) < 0 := by
    apply mul_neg_of_pos_of_neg hs0; linarith
  have e1 : -(√x * (Real.log x ^ 2 / (8 * π) - 0.2985 * Real.log x + 4.62)) - 1.047 * √x
      = -(1 / (8 * π) * (√x * Real.log x ^ 2)) - √x * (- 0.2985 * Real.log x + 5.667) := by ring
  have e2 : √x * (Real.log x ^ 2 / (8 * π) - 0.2985 * Real.log x + 4.62)
      = 1 / (8 * π) * (√x * Real.log x ^ 2) + √x * (- 0.2985 * Real.log x + 5.667)
        - 1.047 * √x := by ring
  rw [abs_lt]
  constructor
  · linarith [hψ.1]
  · linarith [hψ.2]

/-- **Schoenfeld's Corollary 1 with constant `(1 + δ)/(8π)`, eventually**, from RH alone. -/
theorem piBound_asymp (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x₀ : ℝ, PiBound ((1 + δ) / (8 * π)) x₀ := by
  set K : ℝ := 8 * π * 37.386 / δ
  refine ⟨max (10 ^ 30) (Real.exp K), fun x hx => ?_⟩
  have hx30 : 10 ^ 30 ≤ x := le_trans (le_max_left _ _) hx
  have hxK : Real.exp K ≤ x := le_trans (le_max_right _ _) hx
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hpi := Real.pi_pos
  rw [pi_sub_li_eq hx2]
  have I := fun a b (ha : (2 : ℝ) ≤ a) (hab : a ≤ b) => intervalIntegrable_gfun ha hab
  have hsplit : ∫ t in (2 : ℝ)..x, gfun t
      = (∫ t in (2 : ℝ)..599, gfun t) + ∫ t in (599 : ℝ)..x, gfun t :=
    (intervalIntegral.integral_add_adjacent_intervals (I 2 599 (by norm_num) (by norm_num))
      (I 599 x (by norm_num) (by linarith))).symm
  rw [hsplit]
  have hI1 := integral_small
  have hI2 := integral_large hRH (x := x) (by linarith)
  have hc := pi_const_bound
  have hθ := theta_large hRH hx30
  set s := √x with hsdef
  set u := Real.log x with hudef
  have hs1 : 1 ≤ s := by
    rw [hsdef]; rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have huK : K ≤ u := by
    rw [hudef]; calc K = Real.log (Real.exp K) := (Real.log_exp K).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos K) hxK
  have hu0 : 0 < u := by
    have : 0 < K := by positivity
    linarith
  -- `|θ x − x|/u < s u/(8π)`
  have hA : |(θ x - x) / u| < 1 / (8 * π) * (s * u) := by
    rw [abs_div, abs_of_pos hu0, div_lt_iff₀ hu0]
    calc |θ x - x| < 1 / (8 * π) * (s * u ^ 2) := hθ
      _ = 1 / (8 * π) * (s * u) * u := by ring
  -- the rest is `≤ 36.386 s ≤ δ s u/(8π)`
  have hrest : 33 + 0.5 * s + 2.886 ≤ δ / (8 * π) * (s * u) := by
    have h1 : 33 + 0.5 * s + 2.886 ≤ 37.386 * s := by linarith
    have h2 : 37.386 ≤ δ / (8 * π) * u := by
      have : δ / (8 * π) * K = 37.386 := by
        rw [show K = 8 * π * 37.386 / δ from rfl]
        field_simp
      have h3 : δ / (8 * π) * K ≤ δ / (8 * π) * u :=
        mul_le_mul_of_nonneg_left huK (by positivity)
      linarith
    calc 33 + 0.5 * s + 2.886 ≤ 37.386 * s := h1
      _ ≤ δ / (8 * π) * u * s := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = δ / (8 * π) * (s * u) := by ring
  have e : (1 + δ) / (8 * π) * (s * u) = 1 / (8 * π) * (s * u) + δ / (8 * π) * (s * u) := by
    ring
  rw [e]
  set B1 := ∫ t in (2 : ℝ)..599, gfun t
  set B2 := ∫ t in (599 : ℝ)..x, gfun t
  set C := 2 / Real.log 2 - logIntegralTwo
  have a1 := abs_add_le ((θ x - x) / u + (B1 + B2)) C
  have a2 := abs_add_le ((θ x - x) / u) (B1 + B2)
  have a3 := abs_add_le B1 B2
  linarith

end Erdos855RH
