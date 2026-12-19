import Lean

namespace Erdos855.RecursiveWheel

def slots (M a d : Nat) : Nat :=
  ((List.range d).countP fun t => Nat.gcd M (a+1+t) == 1)

theorem slots_periodic (M a d k : Nat) : slots M (a+M*k) d = slots M a d := by
  unfold slots
  apply List.countP_congr
  intro t _
  rw [show a + M * k + 1 + t = (a + 1 + t) + M*k by omega, Nat.gcd_add_mul_left_right]

theorem phase_cover_5 : ∀ r : Fin 30,
    slots 30 r 0 + slots 30 (r.val+28) 7 ≤ 2 ∨
    slots 30 r 7 + slots 30 (r.val+35) 0 ≤ 2 ∨
    slots 30 r 3 + slots 30 (r.val+31) 4 ≤ 2 := by decide

theorem periodic_trim_cover {h : Nat} (k : Nat) (hh : h = 35+30*k) (r : Fin 30) :
    slots 30 r 0 + slots 30 (r.val+(h-7)) 7 ≤ 2 ∨
    slots 30 r 7 + slots 30 (r.val+h) 0 ≤ 2 ∨
    slots 30 r 3 + slots 30 (r.val+(h-4)) 4 ≤ 2 := by
  rw [show r.val+(h-7) = (r.val+28) + 30*k by omega,
      show r.val+h = (r.val+35) + 30*k by omega,
      show r.val+(h-4) = (r.val+31) + 30*k by omega]
  simp only [slots_periodic]
  exact phase_cover_5 r

theorem exclude_common_phase {h C T : Nat} (k : Nat) (hh : h = 35+30*k)
    (hDemand : C + 2 ≤ T) :
    ¬ ∃ r : Fin 30,
      T+1 ≤ C + slots 30 r 0 + slots 30 (r.val+(h-7)) 7 ∧
      T+1 ≤ C + slots 30 r 7 + slots 30 (r.val+h) 0 ∧
      T+1 ≤ C + slots 30 r 3 + slots 30 (r.val+(h-4)) 4 := by
  rintro ⟨r, l, u, m⟩
  rcases periodic_trim_cover k hh r with a | b | c <;> omega

/-- With the bilateral trim omitted, phase 12 satisfies the two remaining tests. -/
theorem one_sided_control :
    2 < slots 30 12 0 + slots 30 40 7 ∧
    2 < slots 30 12 7 + slots 30 47 0 ∧
    slots 30 12 3 + slots 30 43 4 ≤ 2 := by decide

end Erdos855.RecursiveWheel

#print axioms Erdos855.RecursiveWheel.phase_cover_5
#print axioms Erdos855.RecursiveWheel.periodic_trim_cover
#print axioms Erdos855.RecursiveWheel.exclude_common_phase
#print axioms Erdos855.RecursiveWheel.one_sided_control
