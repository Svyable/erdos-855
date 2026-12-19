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
end Erdos855.WheelNoGo
