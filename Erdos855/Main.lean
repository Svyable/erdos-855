module

public import Erdos855.Core
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Erdős 855 from an explicit prime-counting error bound

From `|π(x) - li x| < C √x log x` for `x ≥ x₀` we get, for each `ε > 0` and all large `x`,
`π(x + y) < π x + π y` whenever `(2 + ε) C √x (log x)² ≤ y ≤ x`.  With Schoenfeld's
constant `C = 1/(8π)` this is Corollary 1.2 of Chahal–Elma–Fellini–Vatwani–Vo
(arXiv:2503.02766).
-/

@[expose] public section

open Real Filter

namespace Erdos855

/-- The six conditions on `L = log x` used by `core`, all true for large `L`. -/
lemma eventually_conditions {C ε x₀ : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, 2 ≤ L ∧ Real.exp (-L / 4) ≤ ε / 16 ∧ Real.exp (-L / 8) ≤ ε / 8 ∧
      10 < ε * C * L ^ 2 ∧ (24 * C + 8) * L ^ 3 ≤ Real.exp (ε / 40 * L) ∧
      max x₀ 4 ≤ C * L ^ 3 := by
  have e4 : ∀ᶠ L : ℝ in atTop, Real.exp (-L / 4) ≤ ε / 16 := by
    filter_upwards [eventually_ge_atTop (-4 * Real.log (ε / 16))] with L hL
    rw [← Real.exp_log (show 0 < ε / 16 by positivity)]
    exact Real.exp_le_exp.mpr (by linarith)
  have e8 : ∀ᶠ L : ℝ in atTop, Real.exp (-L / 8) ≤ ε / 8 := by
    filter_upwards [eventually_ge_atTop (-8 * Real.log (ε / 8))] with L hL
    rw [← Real.exp_log (show 0 < ε / 8 by positivity)]
    exact Real.exp_le_exp.mpr (by linarith)
  have e10 : ∀ᶠ L : ℝ in atTop, 10 < ε * C * L ^ 2 := by
    filter_upwards [eventually_ge_atTop (max 1 (11 / (ε * C)))] with L hL
    have h1 : 1 ≤ L := le_trans (le_max_left _ _) hL
    have h2 : 11 / (ε * C) ≤ L := le_trans (le_max_right _ _) hL
    rw [div_le_iff₀ (by positivity)] at h2
    nlinarith
  have ex : ∀ᶠ L : ℝ in atTop, max x₀ 4 ≤ C * L ^ 3 := by
    filter_upwards [eventually_ge_atTop (max 1 (max x₀ 4 / C))] with L hL
    have h1 : 1 ≤ L := le_trans (le_max_left _ _) hL
    have h2 : max x₀ 4 / C ≤ L := le_trans (le_max_right _ _) hL
    rw [div_le_iff₀ hC] at h2
    have h3 : 0 ≤ L * (L - 1) * (L + 1) :=
      mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr h1)) (by linarith)
    have : C * L ≤ C * L ^ 3 := mul_le_mul_of_nonneg_left (by linarith) hC.le
    linarith
  have eo : ∀ᶠ L : ℝ in atTop, (24 * C + 8) * L ^ 3 ≤ Real.exp (ε / 40 * L) := by
    have h := (isLittleO_pow_exp_pos_mul_atTop 3 (show 0 < ε / 40 by positivity)).def
      (show 0 < 1 / (24 * C + 8) by positivity)
    filter_upwards [h, eventually_ge_atTop 0] with L h hL0
    simp only [Real.norm_eq_abs] at h
    rw [abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)] at h
    calc (24 * C + 8) * L ^ 3 ≤ (24 * C + 8) * (1 / (24 * C + 8) * Real.exp (ε / 40 * L)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = Real.exp (ε / 40 * L) := by field_simp
  filter_upwards [eventually_ge_atTop 2, e4, e8, e10, eo, ex] with L h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Erdős 855 in the range `y ≥ (2 + ε) C √x (log x)²`, from `Schoenfeld.PiBound C x₀`. -/
theorem lt_of_piBound {C x₀ : ℝ} (hC : 0 < C) (hπ : Schoenfeld.PiBound C x₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, (2 + ε) * C * (√(x : ℝ) * Real.log x ^ 2) ≤ y → y ≤ x →
      Nat.primeCounting (x + y) < Nat.primeCounting x + Nat.primeCounting y := by
  suffices H : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, (2 + ε) * C * (√(x : ℝ) * Real.log x ^ 2) ≤ y → y ≤ x →
        Nat.primeCounting (x + y) < Nat.primeCounting x + Nat.primeCounting y by
    filter_upwards [H (min ε 1) (lt_min hε one_pos) (min_le_right _ _)] with x hx y hy hyx
    refine hx y (le_trans ?_ hy) hyx
    have : 0 ≤ C * (√(x : ℝ) * Real.log x ^ 2) := by positivity
    nlinarith [min_le_left ε 1]
  intro ε hε hε1
  have hev := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_conditions (x₀ := x₀) hC hε)
  filter_upwards [hev] with x hx y hy hyx
  simp only [Function.comp] at hx
  obtain ⟨hL2, h16, h8, h10, hexp, hx0⟩ := hx
  have hX : (0 : ℝ) < x := by
    rcases Nat.eq_zero_or_pos x with rfl | h
    · simp at hL2; linarith
    · exact_mod_cast h
  have hyx' : (y : ℝ) ≤ x := by exact_mod_cast hyx
  -- the threshold is at least `C (log x)³ ≥ max x₀ 4`
  have hsq : Real.log x / 2 ≤ √(x : ℝ) := by
    have e : √(x : ℝ) = Real.exp (Real.log x / 2) := by rw [Real.exp_half, Real.exp_log hX]
    rw [e]
    linarith [Real.add_one_le_exp (Real.log x / 2)]
  have hthr : max x₀ 4 ≤ (y : ℝ) := by
    have h1 : C * Real.log x ^ 3 ≤ (2 + ε) * C * (√(x : ℝ) * Real.log x ^ 2) := by
      have hL0 : 0 ≤ Real.log x ^ 2 := by positivity
      have : C * Real.log x ^ 3 = 2 * C * ((Real.log x / 2) * Real.log x ^ 2) := by ring
      rw [this]
      have h2 : 2 * C * ((Real.log x / 2) * Real.log x ^ 2) ≤
          2 * C * (√(x : ℝ) * Real.log x ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq hL0) (by positivity)
      have h3 : 0 ≤ C * (√(x : ℝ) * Real.log x ^ 2) := by positivity
      nlinarith
    linarith
  have hY4 : (4 : ℝ) ≤ y := le_trans (le_max_right _ _) hthr
  have hYx0 : x₀ ≤ (y : ℝ) := le_trans (le_max_left _ _) hthr
  have hc := core hC hε hε1 hX hL2 h16 h8 h10 hexp hY4 hyx' hy
  have b1 := hπ ((x + y : ℕ) : ℝ) (by push_cast; linarith)
  have b2 := hπ (x : ℝ) (by linarith)
  have b3 := hπ (y : ℝ) hYx0
  rw [Nat.floor_natCast] at b1 b2 b3
  push_cast at b1
  rw [abs_lt] at b1 b2 b3
  have hli := logIntegral_sub (a := (x : ℝ)) (b := (x : ℝ) + y) (by linarith) (by linarith)
  have hli2 := integral_le_logIntegral (y : ℝ)
  have : ((Nat.primeCounting (x + y) : ℕ) : ℝ) <
      (Nat.primeCounting x : ℝ) + (Nat.primeCounting y : ℝ) := by
    nlinarith [b1.2, b2.1, b3.1]
  exact_mod_cast this

end Erdos855
