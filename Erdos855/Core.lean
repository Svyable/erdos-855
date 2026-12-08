module

public import Erdos855.LogIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The analytic core of the Erdős 855 estimate

For `X` large, `4 ≤ Y ≤ X` and `Y ≥ (2 + ε) C √X (log X)²`, the gain
`∫₂^Y dt/log t - ∫_X^{X+Y} dt/log t` beats `C` times the sum of the three error terms
`√u log u` at `u = X + Y, X, Y`.  The proof splits on whether `log Y ≤ (1/2 + ε/40) log X`.
-/

@[expose] public section

open Real

namespace Erdos855

set_option maxHeartbeats 1600000 in
lemma core {C ε X Y : ℝ} (hC : 0 < C) (hε : 0 < ε) (hε1 : ε ≤ 1) (hX : 0 < X)
    (hL2 : 2 ≤ Real.log X)
    (h16 : Real.exp (-Real.log X / 4) ≤ ε / 16)
    (h8 : Real.exp (-Real.log X / 8) ≤ ε / 8)
    (h10 : 10 < ε * C * Real.log X ^ 2)
    (hexp : (24 * C + 8) * Real.log X ^ 3 ≤ Real.exp (ε / 40 * Real.log X))
    (hY4 : 4 ≤ Y) (hYX : Y ≤ X)
    (hthr : (2 + ε) * C * (√X * Real.log X ^ 2) ≤ Y) :
    C * (√(X + Y) * Real.log (X + Y) + √X * Real.log X + √Y * Real.log Y) <
      (∫ t in (2:ℝ)..Y, 1 / Real.log t) - ∫ t in X..X + Y, 1 / Real.log t := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log X := ⟨_, rfl⟩
  rw [← hLdef] at hL2 h16 h8 h10 hexp hthr ⊢
  obtain ⟨S, hSdef⟩ : ∃ S, S = √X := ⟨_, rfl⟩
  rw [← hSdef] at hthr ⊢
  have hXe : X = Real.exp L := by rw [hLdef, Real.exp_log hX]
  have hSe : S = Real.exp (L / 2) := by rw [hSdef, Real.exp_half, ← hXe]
  have hS1 : 1 ≤ S := by rw [hSe]; exact Real.one_le_exp (by linarith)
  have hS0 : 0 ≤ S := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hYpos : 0 < Y := by linarith
  have hlY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlYL : Real.log Y ≤ L := hLdef ▸ Real.log_le_log hYpos hYX
  have hsY : √Y = Real.exp (Real.log Y / 2) := by rw [Real.exp_half, Real.exp_log hYpos]
  have hupper : (∫ t in X..X + Y, 1 / Real.log t) ≤ Y / L := by
    have := integral_inv_log_le (a := X) (b := X + Y) (by linarith) (by linarith)
    rwa [add_sub_cancel_left, ← hLdef] at this
  have hP0 : 0 < C * (S * L ^ 2) := mul_pos hC (mul_pos (by linarith) (pow_pos hLpos 2))
  rcases le_or_gt (Real.log Y) ((1 / 2 + ε / 40) * L) with hA | hB
  · -- Regime A: `Y` is at most about `X ^ (1/2 + ε/40)`.
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 / 2 + ε / 40 := ⟨_, rfl⟩
    rw [← hθ] at hA
    have hθ0 : 0 < θ := by rw [hθ]; positivity
    have hθ34 : θ ≤ 3 / 4 := by rw [hθ]; linarith
    have hYsmall : Y ≤ ε / 16 * X := by
      have h1 : Y ≤ Real.exp (θ * L) := by
        rw [← Real.exp_log hYpos]; exact Real.exp_le_exp.mpr hA
      have h2 : Real.exp (θ * L) ≤ Real.exp (-L / 4) * X := by
        rw [hXe, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      calc Y ≤ Real.exp (-L / 4) * X := h1.trans h2
        _ ≤ ε / 16 * X := mul_le_mul_of_nonneg_right h16 hX.le
    have hsqXY : √(X + Y) ≤ (1 + ε / 32) * S := by
      rw [hSdef, ← Real.sqrt_sq (show 0 ≤ 1 + ε / 32 by linarith),
        ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sq_nonneg ε) hX.le])
    have hlogXY : Real.log (X + Y) ≤ (1 + ε / 16) * L := by
      have h1 : X + Y ≤ X * (1 + ε / 16) := by nlinarith
      have h2 : Real.log (X + Y) ≤ L + Real.log (1 + ε / 16) := by
        rw [hLdef, ← Real.log_mul hX.ne' (by positivity)]
        exact Real.log_le_log (by linarith) h1
      have h3 : Real.log (1 + ε / 16) ≤ ε / 16 := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + ε / 16 by positivity); linarith
      nlinarith
    have hsqY : √Y ≤ S * Real.exp (-L / 8) := by
      rw [hsY, hSe, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hYterm : √Y * Real.log Y ≤ ε / 8 * (S * L) := by
      calc √Y * Real.log Y ≤ (S * Real.exp (-L / 8)) * L :=
            mul_le_mul hsqY hlYL hlY.le (by positivity)
        _ ≤ (S * (ε / 8)) * L :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 hS0) hL0
        _ = ε / 8 * (S * L) := by ring
    have hE : √(X + Y) * Real.log (X + Y) + S * L + √Y * Real.log Y ≤
        (2 + ε / 4) * (S * L) := by
      have h1 : √(X + Y) * Real.log (X + Y) ≤ ((1 + ε / 32) * S) * ((1 + ε / 16) * L) :=
        mul_le_mul hsqXY hlogXY (Real.log_nonneg (by linarith))
          (mul_nonneg (by linarith) hS0)
      have h2 : ((1 + ε / 32) * S) * ((1 + ε / 16) * L) ≤ (1 + ε / 8) * (S * L) := by
        have : (1 + ε / 32) * (1 + ε / 16) ≤ 1 + ε / 8 := by nlinarith
        have hSL : 0 ≤ S * L := mul_nonneg hS0 hL0
        calc ((1 + ε / 32) * S) * ((1 + ε / 16) * L)
            = ((1 + ε / 32) * (1 + ε / 16)) * (S * L) := by ring
          _ ≤ (1 + ε / 8) * (S * L) := mul_le_mul_of_nonneg_right this hSL
      linarith
    have hθL : 0 < θ * L := mul_pos hθ0 hLpos
    have hlow : (Y - 2) / (θ * L) ≤ ∫ t in (2:ℝ)..Y, 1 / Real.log t := by
      calc (Y - 2) / (θ * L) ≤ (Y - 2) / Real.log Y :=
            div_le_div_of_nonneg_left (by linarith) hlY hA
        _ ≤ _ := le_integral_inv_log le_rfl (by linarith)
    have hG : ((1 - θ) * Y - 2) / (θ * L) ≤
        (∫ t in (2:ℝ)..Y, 1 / Real.log t) - ∫ t in X..X + Y, 1 / Real.log t := by
      have e : ((1 - θ) * Y - 2) / (θ * L) = (Y - 2) / (θ * L) - Y / L := by
        field_simp; ring
      linarith only [e, hlow, hupper]
    obtain ⟨P, hP⟩ : ∃ P, P = C * (S * L ^ 2) := ⟨_, rfl⟩
    rw [← hP] at hP0
    have hthr' : (2 + ε) * P ≤ Y := by rw [hP]; linarith [hthr]
    have hP10 : 10 < ε * P := by
      have : ε * C * L ^ 2 ≤ ε * C * L ^ 2 * S :=
        le_mul_of_one_le_right (by positivity) hS1
      have e : ε * P = ε * C * L ^ 2 * S := by rw [hP]; ring
      linarith
    have hk : ε / 5 ≤ (1 - θ) * (2 + ε) - θ * (2 + ε / 4) := by
      rw [hθ]; nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr hε1), hε]
    have hkey : θ * L * (C * ((2 + ε / 4) * (S * L))) < (1 - θ) * Y - 2 := by
      have e1 : θ * L * (C * ((2 + ε / 4) * (S * L))) = θ * (2 + ε / 4) * P := by
        rw [hP]; ring
      have h1 : (1 - θ) * ((2 + ε) * P) ≤ (1 - θ) * Y :=
        mul_le_mul_of_nonneg_left hthr' (by linarith)
      have h2 : ε / 5 * P ≤ ((1 - θ) * (2 + ε) - θ * (2 + ε / 4)) * P :=
        mul_le_mul_of_nonneg_right hk hP0.le
      rw [e1]; linarith only [h1, h2, hP10]
    have hfin : C * ((2 + ε / 4) * (S * L)) < ((1 - θ) * Y - 2) / (θ * L) := by
      rw [lt_div_iff₀ hθL]; linarith only [hkey]
    have hCE := mul_le_mul_of_nonneg_left hE hC.le
    linarith only [hCE, hfin, hG]
  · -- Regime B: `Y` is larger than `X ^ (1/2 + ε/40)`.
    have hl2 : 1 / 2 ≤ Real.log 2 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 / 2 by norm_num)
      rw [one_div, Real.log_inv] at this; linarith
    have hl2' : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
    have hsplit : (∫ t in (2:ℝ)..Y, 1 / Real.log t) =
        (∫ t in (2:ℝ)..Y / 2, 1 / Real.log t) + ∫ t in Y / 2..Y, 1 / Real.log t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_inv_log le_rfl (by linarith))
        (intervalIntegrable_inv_log (by linarith) (by linarith))).symm
    have hlogY2 : Real.log (Y / 2) = Real.log Y - Real.log 2 :=
      Real.log_div hYpos.ne' (by norm_num)
    have hM1 : 1 ≤ L - Real.log 2 := by linarith
    have hI1 : (Y / 2 - 2) / (L - Real.log 2) ≤ ∫ t in (2:ℝ)..Y / 2, 1 / Real.log t := by
      calc (Y / 2 - 2) / (L - Real.log 2) ≤ (Y / 2 - 2) / Real.log (Y / 2) :=
            div_le_div_of_nonneg_left (by linarith) (Real.log_pos (by linarith))
              (by rw [hlogY2]; linarith)
        _ ≤ _ := le_integral_inv_log le_rfl (by linarith)
    have hI2 : (Y / 2) / L ≤ ∫ t in Y / 2..Y, 1 / Real.log t := by
      calc (Y / 2) / L ≤ (Y / 2) / Real.log Y :=
            div_le_div_of_nonneg_left (by linarith) hlY hlYL
        _ = (Y - Y / 2) / Real.log Y := by ring
        _ ≤ _ := le_integral_inv_log (by linarith) (by linarith)
    have hG : Y * Real.log 2 / (2 * L ^ 2) - 2 ≤
        (∫ t in (2:ℝ)..Y, 1 / Real.log t) - ∫ t in X..X + Y, 1 / Real.log t := by
      have hMpos : 0 < L - Real.log 2 := by linarith
      have e : (Y / 2 - 2) / (L - Real.log 2) + (Y / 2) / L - Y / L =
          (Y / 2) * Real.log 2 / ((L - Real.log 2) * L) - 2 / (L - Real.log 2) := by
        field_simp; ring
      have h1 : Y * Real.log 2 / (2 * L ^ 2) ≤
          (Y / 2) * Real.log 2 / ((L - Real.log 2) * L) := by
        rw [div_le_div_iff₀ (mul_pos two_pos (pow_pos hLpos 2)) (mul_pos hMpos hLpos)]
        have := mul_le_mul_of_nonneg_left (show L - Real.log 2 ≤ L by linarith)
          (mul_nonneg (mul_nonneg hYpos.le (by linarith : (0:ℝ) ≤ Real.log 2)) hL0)
        linarith
      have h2 : 2 / (L - Real.log 2) ≤ 2 := by rw [div_le_iff₀ hMpos]; linarith
      linarith only [e, h1, h2, hsplit, hI1, hI2, hupper]
    have hsqXY : √(X + Y) ≤ 2 * S := by
      have e : (2:ℝ) * √X = √(4 * X) := by
        rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hSdef, e]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlogXY : Real.log (X + Y) ≤ 2 * L := by
      have : Real.log (X + Y) ≤ Real.log (2 * X) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) hX.ne'] at this
      linarith
    have hsqY : √Y ≤ S := by rw [hSdef]; exact Real.sqrt_le_sqrt hYX
    have hE : √(X + Y) * Real.log (X + Y) + S * L + √Y * Real.log Y ≤ 6 * (S * L) := by
      have h1 : √(X + Y) * Real.log (X + Y) ≤ (2 * S) * (2 * L) :=
        mul_le_mul hsqXY hlogXY (Real.log_nonneg (by linarith)) (by linarith)
      have h3 : √Y * Real.log Y ≤ S * L := mul_le_mul hsqY hlYL hlY.le hS0
      linarith
    have hYbig : S * ((24 * C + 8) * L ^ 3) < Y := by
      have h1 : Real.exp ((1 / 2 + ε / 40) * L) < Y := by
        rw [← Real.exp_log hYpos]; exact Real.exp_lt_exp.mpr hB
      have h2 : Real.exp ((1 / 2 + ε / 40) * L) = S * Real.exp (ε / 40 * L) := by
        rw [hSe, ← Real.exp_add]; ring_nf
      have h3 : S * ((24 * C + 8) * L ^ 3) ≤ S * Real.exp (ε / 40 * L) :=
        mul_le_mul_of_nonneg_left hexp hS0
      linarith
    have hL23 : L ^ 2 ≤ L ^ 3 := by
      have := mul_nonneg (sq_nonneg L) (show 0 ≤ L - 1 by linarith)
      linarith
    have hSL3 : L ^ 3 ≤ S * L ^ 3 := le_mul_of_one_le_left (pow_nonneg hL0 3) hS1
    have hkey : 12 * C * S * L ^ 3 + 4 * L ^ 2 < Y * Real.log 2 := by
      have : Y * (1 / 2) ≤ Y * Real.log 2 := mul_le_mul_of_nonneg_left hl2 hYpos.le
      linarith only [this, hYbig, hL23, hSL3]
    have hfin : C * (6 * (S * L)) < Y * Real.log 2 / (2 * L ^ 2) - 2 := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ (mul_pos two_pos (pow_pos hLpos 2))]
      have e : (C * (6 * (S * L)) + 2) * (2 * L ^ 2) = 12 * C * S * L ^ 3 + 4 * L ^ 2 := by
        ring
      linarith only [e, hkey]
    have hCE := mul_le_mul_of_nonneg_left hE hC.le
    linarith only [hCE, hfin, hG]

end Erdos855
