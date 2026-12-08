module

public import Erdos855.Main

/-!
# Counting exceptions to Erdős 855

From `Schoenfeld.PiBound C x₀`, the number of pairs `2 ≤ y ≤ x ≤ X` with
`π x + π y < π (x + y)` is `O(X^{3/2} (log X)²)`.  This is Corollary 1.5 of
Chahal–Elma–Fellini–Vatwani–Vo (arXiv:2503.02766), via `lt_of_piBound` with `ε = 1`.
-/

@[expose] public section

open Real Filter Asymptotics

namespace Erdos855

/-- The set of exceptional pairs counted in the exceptions variant of Erdős 855. -/
def badPairs (X : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 X ×ˢ Finset.Icc 2 X).filter fun p : ℕ × ℕ =>
    p.2 ≤ p.1 ∧ Nat.primeCounting p.1 + Nat.primeCounting p.2 < Nat.primeCounting (p.1 + p.2)

/-- The threshold function `3 C √x (log x)²`. -/
noncomputable def thr (C : ℝ) (x : ℕ) : ℝ := (2 + 1) * C * (√(x : ℝ) * Real.log x ^ 2)

lemma thr_mono {C : ℝ} (hC : 0 < C) {a X : ℕ} (ha : 1 ≤ a) (haX : a ≤ X) :
    thr C a ≤ thr C X := by
  unfold thr
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have haX' : (a : ℝ) ≤ X := by exact_mod_cast haX
  have hl0 : 0 ≤ Real.log a := Real.log_nonneg ha'
  have hl : Real.log a ≤ Real.log X := Real.log_le_log (by linarith) haX'
  have h1 : √(a : ℝ) ≤ √(X : ℝ) := Real.sqrt_le_sqrt haX'
  have h2 : Real.log a ^ 2 ≤ Real.log X ^ 2 := pow_le_pow_left₀ hl0 hl 2
  have h3 : √(a : ℝ) * Real.log a ^ 2 ≤ √(X : ℝ) * Real.log X ^ 2 :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

lemma card_badPairs_le {C x₀ : ℝ} (hC : 0 < C) (hπ : Schoenfeld.PiBound C x₀) :
    ∃ N : ℕ, ∀ X : ℕ, ((badPairs X).card : ℝ) ≤ (X + 1) * (N + 1 + thr C X) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (lt_of_piBound hC hπ (ε := 1) one_pos)
  refine ⟨N, fun X => ?_⟩
  classical
  let B : ℕ → Finset ℕ := fun a =>
    if a < N then Finset.range (a + 1) else Finset.range ⌈thr C a⌉₊
  have hsub : badPairs X ⊆
      (Finset.Icc 2 X).biUnion fun a => (B a).image fun b => (a, b) := by
    intro p hp
    simp only [badPairs, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨ha, hb⟩, hba, hbad⟩ := hp
    simp only [Finset.mem_biUnion, Finset.mem_image]
    refine ⟨p.1, ha, p.2, ?_, rfl⟩
    simp only [B]
    split_ifs with hN'
    · exact Finset.mem_range.mpr (by omega)
    · refine Finset.mem_range.mpr (Nat.lt_ceil.mpr ?_)
      by_contra hcon
      have := hN p.1 (by omega) p.2 (not_lt.mp hcon) hba
      omega
  have hcardB : ∀ a ∈ Finset.Icc 2 X, ((B a).card : ℝ) ≤ N + 1 + thr C X := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    have hthr0 : 0 ≤ thr C X := by unfold thr; positivity
    simp only [B]
    split_ifs with hN'
    · rw [Finset.card_range]
      have : ((a + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN'
      linarith
    · rw [Finset.card_range]
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ thr C a by unfold thr; positivity)
      have h2 := thr_mono hC (a := a) (X := X) (by omega) ha.2
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
  calc ((badPairs X).card : ℝ)
      ≤ (((Finset.Icc 2 X).biUnion fun a => (B a).image fun b => (a, b)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ a ∈ Finset.Icc 2 X, (((B a).image fun b => (a, b)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ a ∈ Finset.Icc 2 X, ((B a).card : ℝ) := by
        gcongr with a ha
        exact_mod_cast Finset.card_image_le
    _ ≤ ∑ _a ∈ Finset.Icc 2 X, ((N : ℝ) + 1 + thr C X) := Finset.sum_le_sum hcardB
    _ = ((Finset.Icc 2 X).card : ℝ) * (N + 1 + thr C X) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (X + 1) * (N + 1 + thr C X) := by
        have hthr0 : 0 ≤ thr C X := by unfold thr; positivity
        have : ((Finset.Icc 2 X).card : ℝ) ≤ X + 1 := by
          rw [Nat.card_Icc]
          have : X + 1 - 2 ≤ X + 1 := Nat.sub_le _ _
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right this (by positivity)

/-- Erdős 855, exceptions: `#{2 ≤ y ≤ x ≤ X : π x + π y < π (x + y)} = O(X^{3/2} (log X)²)`. -/
theorem exceptions_of_piBound {C x₀ : ℝ} (hC : 0 < C) (hπ : Schoenfeld.PiBound C x₀) :
    (fun X : ℕ => (((badPairs X).card : ℕ) : ℝ)) =O[atTop]
      fun X : ℕ => (X : ℝ) ^ (3 / 2 : ℝ) * Real.log X ^ 2 := by
  obtain ⟨N, hN⟩ := card_badPairs_le hC hπ
  refine IsBigO.of_bound (2 * (N + 1 + 3 * C)) ?_
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hlog, eventually_ge_atTop 1] with X hL hX1
  simp only [Function.comp] at hL
  have hX1' : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hXpos : (0 : ℝ) < X := by linarith
  have hpow : (X : ℝ) ^ (3 / 2 : ℝ) = X * √(X : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hXpos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), hpow]
  have hS1 : 1 ≤ √(X : ℝ) := by rw [Real.one_le_sqrt]; exact hX1'
  have hL2 : 1 ≤ Real.log X ^ 2 := by nlinarith
  have hQ : 1 ≤ √(X : ℝ) * Real.log X ^ 2 := by nlinarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc (((badPairs X).card : ℕ) : ℝ) ≤ (X + 1) * (N + 1 + thr C X) := hN X
    _ ≤ (2 * X) * ((N + 1) * (√(X : ℝ) * Real.log X ^ 2) +
          3 * C * (√(X : ℝ) * Real.log X ^ 2)) := by
        unfold thr
        apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
        nlinarith
    _ = 2 * (N + 1 + 3 * C) * (X * √(X : ℝ) * Real.log X ^ 2) := by ring

end Erdos855
