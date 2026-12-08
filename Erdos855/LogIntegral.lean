module

public import Erdos855.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Elementary estimates for the logarithmic integral

Bounds on `∫ t in a..b, 1 / log t` for `2 ≤ a ≤ b`, the identity
`li b - li a = ∫ t in a..b, 1 / log t`, and `∫ t in 2..x, 1 / log t ≤ li x`.
-/

@[expose] public section

open Real MeasureTheory intervalIntegral Set

namespace Erdos855

lemma continuousOn_inv_log : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Ici 2) := by
  refine ContinuousOn.div continuousOn_const (Real.continuousOn_log.mono ?_) ?_
  · intro x hx
    simp only [mem_compl_iff, mem_singleton_iff]
    have : (2:ℝ) ≤ x := hx
    linarith
  · intro x hx
    have : (2:ℝ) ≤ x := hx
    exact (Real.log_pos (by linarith)).ne'

lemma intervalIntegrable_inv_log {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume a b := by
  refine (continuousOn_inv_log.mono ?_).intervalIntegrable
  intro x hx
  rw [uIcc, mem_Icc] at hx
  exact le_trans (le_min ha hb) hx.1

lemma integral_inv_log_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / Real.log t) ≤ (b - a) / Real.log a := by
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  calc (∫ t in a..b, 1 / Real.log t) ≤ ∫ _t in a..b, 1 / Real.log a := by
        refine integral_mono_on hab (intervalIntegrable_inv_log ha (by linarith))
          intervalIntegrable_const ?_
        intro x hx
        exact one_div_le_one_div_of_le hla (Real.log_le_log (by linarith) hx.1)
    _ = (b - a) / Real.log a := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

lemma le_integral_inv_log {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b - a) / Real.log b ≤ ∫ t in a..b, 1 / Real.log t := by
  calc (b - a) / Real.log b = ∫ _t in a..b, 1 / Real.log b := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ ∫ t in a..b, 1 / Real.log t := by
        refine integral_mono_on hab intervalIntegrable_const
          (intervalIntegrable_inv_log ha (by linarith)) ?_
        intro x hx
        exact one_div_le_one_div_of_le (Real.log_pos (by linarith [hx.1]))
          (Real.log_le_log (by linarith [hx.1]) hx.2)

lemma logIntegralTwo_nonneg : 0 ≤ Real.logIntegralTwo := by
  unfold Real.logIntegralTwo
  refine setIntegral_nonneg measurableSet_Ioo ?_
  intro u hu
  obtain ⟨h0, h1⟩ := hu
  have ha : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
  have hb : Real.log (1 - u) < 0 := Real.log_neg (by linarith) (by linarith)
  have hab : Real.log (1 + u) + Real.log (1 - u) < 0 := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_neg (by nlinarith) (by nlinarith)
  rw [div_add_div _ _ ha.ne' hb.ne]
  exact div_nonneg_of_nonpos (by linarith) (by nlinarith)

lemma logIntegral_sub {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Real.logIntegral b - Real.logIntegral a = ∫ t in a..b, 1 / Real.log t := by
  unfold Real.logIntegral
  rw [add_sub_add_left_eq_sub]
  exact integral_interval_sub_left (intervalIntegrable_inv_log le_rfl hb)
    (intervalIntegrable_inv_log le_rfl ha)

lemma integral_le_logIntegral (x : ℝ) :
    (∫ t in (2:ℝ)..x, 1 / Real.log t) ≤ Real.logIntegral x := by
  unfold Real.logIntegral
  linarith [logIntegralTwo_nonneg]

end Erdos855
