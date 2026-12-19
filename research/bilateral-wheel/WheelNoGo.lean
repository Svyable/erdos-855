import Lean

namespace Erdos855.WheelNoGo

/-- A short prime-free window, and a long-window sieve with density below a
fixed wheel, are enough to make the entire fixed-wheel screen pass. -/
theorem all_trims_survive
    (P : Nat → Nat) (L R : Nat → Nat) (h threshold scale upper lower E F : Nat)
    (hscale : 0 < scale) (hmono : ∀ x ≤ h, P x ≤ P h)
    (hsmall : ∀ i j : Nat, 0 < i+j → i+j < threshold → i+j ≤ h →
      P (h-(i+j)) = P h ∧ 1 ≤ L i + R j)
    (hlargeCount : ∀ d : Nat, threshold ≤ d → d ≤ h →
      scale * (P h - P (h-d)) ≤ d * upper + E)
    (hlargeSlots : ∀ i j : Nat, threshold ≤ i+j → i+j ≤ h →
      (i+j)*lower ≤ scale * (L i + R j) + F)
    (hLargeGap : ∀ d : Nat, threshold ≤ d →
      d*upper + E + scale + F ≤ d*lower) :
    ∀ i j : Nat, 0 < i+j → i+j ≤ h →
      P h + 1 ≤ P (h-(i+j)) + L i + R j := by
  intro i j hpos hroom
  by_cases hs : i+j < threshold
  · obtain ⟨heq, hslots⟩ := hsmall i j hpos hs hroom
    omega
  · have hd : threshold ≤ i+j := by omega
    have hCount := hlargeCount (i+j) hd hroom
    have hSlots := hlargeSlots i j hd hroom
    have hGap := hLargeGap (i+j) hd
    have hDiffScale : scale * ((P h-P (h-(i+j)))+1) ≤ scale * (L i + R j) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hh := Nat.le_of_mul_le_mul_left hDiffScale hscale
    have hm := hmono (h-(i+j)) (by omega)
    omega


/-- One integer unit of density gap suffices once d dominates the endpoint errors. -/
theorem threshold_from_density_gap {lower upper d C : Nat} (gap : upper < lower)
    (large : C ≤ d) : d*upper + C ≤ d*lower := by
  calc
    d*upper + C ≤ d*upper + d := Nat.add_le_add_left large _
    _ = d*(upper+1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ d*lower := Nat.mul_le_mul_left d (by omega)

#print axioms threshold_from_density_gap
#print axioms all_trims_survive

/-- Shift a common multiple beyond a fixed width. Every point in its terminal
window has an explicit proper divisor and hence cannot be prime. -/
theorem terminal_window_divisor {base c width : Nat} (positive : 0 < base)
    (room : width + 1 ≤ c)
    (covered : ∀ a, 2 ≤ a → a ≤ c → a ∣ base) :
    ∀ j, j < width → ∃ a, 2 ≤ a ∧ a < base+c-j ∧ a ∣ base+c-j := by
  intro j hj
  have h : base+c-j = base+(c-j) := by omega
  refine ⟨c-j, by omega, by omega, ?_⟩
  rw [h]
  exact Nat.dvd_add (covered _ (by omega) (by omega)) (Nat.dvd_refl _)

/-- Constructive common multiple for the interval [1,c]. -/
def initialProduct : Nat → Nat
  | 0 => 1
  | d+1 => (d+1) * initialProduct d

theorem dvd_initialProduct {a c : Nat} (ha : 0 < a) (hc : a ≤ c) :
    a ∣ initialProduct c := by
  induction c with
  | zero => omega
  | succ c ih =>
    rw [initialProduct]
    if h : a = c+1 then
      rw [h]
      exact Nat.dvd_mul_right _ _
    else
      exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

theorem initialProduct_pos (c : Nat) : 0 < initialProduct c := by
  induction c with
  | zero => decide
  | succ c ih => rw [initialProduct]; exact Nat.mul_pos (by omega) ih

/-- Arbitrarily large widths congruent to 1 modulo any nontrivial wheel have
a uniformly prescribed terminal window of explicit composite numbers. -/
theorem arbitrarily_late_terminal_window (M width limit : Nat) (hM : 1 < M) :
    ∃ h, limit < h ∧ h % M = 1 ∧ width ≤ h ∧
      ∀ j, j < width → ∃ a, 2 ≤ a ∧ a < h-j ∧ a ∣ h-j := by
  let c := 1 + M * (width+1)
  have hc₁ : width + 1 ≤ c := by
    have h := Nat.mul_le_mul_right (width+1) (show 1 ≤ M by omega)
    simp only [Nat.one_mul] at h
    omega
  let t := initialProduct c * (limit+1)
  let base := M * t
  have ht : limit+1 ≤ t := by
    have h := Nat.mul_le_mul_right (limit+1) (show 1 ≤ initialProduct c from initialProduct_pos c)
    simpa [t] using h
  have hb : t ≤ base := by
    have h := Nat.mul_le_mul_right t (show 1 ≤ M by omega)
    simpa [base] using h
  refine ⟨base+c, by omega, ?_, by omega, ?_⟩
  · rw [show base+c = 1 + M*(t + (width+1)) by simp [base, c, Nat.mul_add]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hM]
  · apply terminal_window_divisor (by omega) hc₁
    intro a ha hc
    exact Nat.dvd_trans (dvd_initialProduct (by omega) hc)
      (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))

#print axioms arbitrarily_late_terminal_window
end Erdos855.WheelNoGo
