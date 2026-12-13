import Erdos855RH.PackingScreen

open scoped Nat.Prime

namespace Erdos855

/-- Number of slots in a width-`d` interval after the modulus wheel. -/
def wheelCapacity (M a d : ℕ) : ℕ :=
  Nat.count (fun t => M.Coprime (a+1+t)) d

lemma primeCount_sub_eq_count (a d : ℕ) :
    π (a+d) - π a = Nat.count (fun t => Nat.Prime (a+1+t)) d := by
  simp only [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting']
  rw [show a+d+1 = a+1+d by omega, Nat.count_add]
  omega

lemma primeCount_sub_le_wheel (M a d : ℕ)
    (hs : ∀ p : ℕ, Nat.Prime p → p ∣ M → p ≤ a) :
    π (a+d) - π a ≤ wheelCapacity M a d := by
  rw [primeCount_sub_eq_count, wheelCapacity, Nat.count_eq_card_filter_range,
    Nat.count_eq_card_filter_range]
  apply Finset.card_mono
  intro t ht
  rcases Finset.mem_filter.mp ht with ⟨htr, htp⟩
  refine Finset.mem_filter.mpr ⟨htr, Nat.Coprime.symm ?_⟩
  apply (Nat.Prime.coprime_iff_not_dvd htp).mpr
  intro hd
  have h := hs (a+1+t) htp hd
  omega

lemma wheelCapacity_add_mul (M a d k : ℕ) :
    wheelCapacity M (a+M*k) d = wheelCapacity M a d := by
  unfold wheelCapacity
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext t
  simp only [Finset.mem_filter]
  rw [show a+M*k+1+t = (a+1+t)+M*k by ac_rfl, Nat.coprime_add_mul_left_right]

/-- The two edge trims share one starting residue, simultaneously for all
allowed choices of trim lengths. -/
theorem widthMinimal_wheel (N x h M : ℕ) (hw : WidthMinimal N x h)
    (hM : 0 < M) (hs : ∀ p : ℕ, Nat.Prime p → p ∣ M → p ≤ N) :
    ∃ r < M, ∀ i j : ℕ, 0 < i+j → N+i+j ≤ h →
      π h + 1 ≤ π (h-i-j) + wheelCapacity M r i + wheelCapacity M (r+(h-j)) j := by
  refine ⟨x % M, Nat.mod_lt _ hM, fun i j hp hperm => ?_⟩
  have hx := hw.1
  have ht := widthMinimal_trim hw hp hperm
  have ha := primeCount_sub_le_wheel M x i (fun p hpp hpM => (hs p hpp hpM).trans hx)
  have hb := primeCount_sub_le_wheel M (x+h-j) j (fun p hpp hpM => (hs p hpp hpM).trans (by omega))
  have hm := Nat.monotone_primeCounting (show x ≤ x+i by omega)
  have hxb : x+h-j+j = x+h := by omega
  rw [hxb] at hb
  have hdecomp : x % M + M * (x / M) = x := Nat.mod_add_div _ _
  conv at ha => rhs; rw [← hdecomp, wheelCapacity_add_mul]
  have hd : x+h-j = (x%M+(h-j))+M*(x/M) := by omega
  conv at hb => rhs; rw [hd, wheelCapacity_add_mul]
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma wheel210_residue155_certificate :
    ∀ r : Fin 210,
      wheelCapacity 210 r 0 + wheelCapacity 210 (r.val+148) 7 ≤ 2 ∨
      wheelCapacity 210 r 7 + wheelCapacity 210 (r.val+155) 0 ≤ 2 ∨
      wheelCapacity 210 r 3 + wheelCapacity 210 (r.val+151) 4 ≤ 2 := by
  decide +revert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma wheel210_prime_factors : ∀ p : ℕ, Nat.Prime p → p ∣ 210 → p ≤ 7 := by
  intro p hp hd
  have hpl := Nat.le_of_dvd (by decide : 0 < 210) hd
  have ht : ∀ p : Fin 211, Nat.Prime p.val → p.val ∣ 210 → p.val ≤ 7 := by decide +revert
  exact ht ⟨p, by omega⟩ hp hd

lemma wheel210_right_period (r k j : ℕ) (hj : j ≤ 155) :
    wheelCapacity 210 (r + (155+210*k-j)) j =
      wheelCapacity 210 (r+(155-j)) j := by
  rw [show r+(155+210*k-j) = (r+(155-j))+210*k by omega,
    wheelCapacity_add_mul]

/-- Excludes an entire periodic class of minimum violating widths whenever
the initial-count boundary supplies at least two primes in its last seven slots. -/
theorem residue155_not_minimal (N x h k : ℕ) (hN : 7 ≤ N) (hh : h = 155 + 210*k)
    (hroom : N+7 ≤ h) (hprime : π (h-7) + 2 ≤ π h) :
    ¬WidthMinimal N x h := by
  intro hw
  obtain ⟨r, hr, hs⟩ := widthMinimal_wheel N x h 210 hw (by decide)
    (fun p hp hd => (wheel210_prime_factors p hp hd).trans hN)
  have e₁ := hs 0 7 (by decide) (by omega)
  have e₂ := hs 7 0 (by decide) (by omega)
  have e₃ := hs 3 4 (by decide) (by omega)
  have hp₁ : wheelCapacity 210 (r+(h-7)) 7 = wheelCapacity 210 (r+148) 7 := by
    rw [hh]
    exact wheel210_right_period r k 7 (by decide)
  have hp₂ : wheelCapacity 210 (r+(h-0)) 0 = wheelCapacity 210 (r+155) 0 := by
    rw [hh]
    exact wheel210_right_period r k 0 (by decide)
  have hp₃ : wheelCapacity 210 (r+(h-4)) 4 = wheelCapacity 210 (r+151) 4 := by
    rw [hh]
    exact wheel210_right_period r k 4 (by decide)
  have contra {A B : ℕ} (hlow : A+B ≤ 2)
      (hhigh : π h + 1 ≤ π (h-7) + A + B) : False := by omega
  have fails := wheel210_residue155_certificate ⟨r, hr⟩
  change (wheelCapacity 210 r 0 + wheelCapacity 210 (r+148) 7 ≤ 2 ∨
    wheelCapacity 210 r 7 + wheelCapacity 210 (r+155) 0 ≤ 2 ∨
    wheelCapacity 210 r 3 + wheelCapacity 210 (r+151) 4 ≤ 2) at fails
  rcases fails with e | e | e
  · apply contra e
    rw [← hp₁, ← show h-0-7 = h-7 by omega]
    exact e₁
  · apply contra e
    rw [← hp₂, ← show h-7-0 = h-7 by omega]
    exact e₂
  · apply contra e
    rw [← hp₃, ← show h-3-4 = h-7 by omega]
    exact e₃

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem width155_not_minimal (x : ℕ) : ¬WidthMinimal 7 x 155 :=
  residue155_not_minimal 7 x 155 0 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- One phase survives both one-sided tests at every width up to 24,
yet fails the bilateral trim at (3,4). -/
theorem wheel155_separates_joint_from_one_sided :
    (∀ k : Fin 24, let d := k.val + 1
      π 155 + 1 ≤ π (155-d) + wheelCapacity 210 102 d ∧
      π 155 + 1 ≤ π (155-d) + wheelCapacity 210 (102+(155-d)) d) ∧
    π 148 + wheelCapacity 210 102 3 + wheelCapacity 210 (102+151) 4 < π 155 + 1 := by
  decide +revert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma wheel210_width39_certificate :
    ∀ r : Fin 210,
      π 16 + wheelCapacity 210 r 0 + wheelCapacity 210 (r.val+16) 23 < π 39 + 1 ∨
      π 36 + wheelCapacity 210 r 1 + wheelCapacity 210 (r.val+37) 2 < π 39 + 1 := by
  decide +revert

theorem width39_not_minimal (x : ℕ) : ¬WidthMinimal 7 x 39 := by
  intro hw
  obtain ⟨r, hr, hs⟩ := widthMinimal_wheel 7 x 39 210 hw (by decide) wheel210_prime_factors
  rcases wheel210_width39_certificate ⟨r, hr⟩ with e | e
  · exact (Nat.not_lt_of_ge (hs 0 23 (by decide) (by decide))) e
  · exact (Nat.not_lt_of_ge (hs 1 2 (by decide) (by decide))) e

/-- Joint screen for every split whose combined trim has width at most 24.
Coordinates are bounded explicitly to make the finite positive controls kernel-checkable. -/
def jointScreen24 (M h r : ℕ) : Prop :=
  ∀ i j : Fin 25, 0 < i.val+j.val → i.val+j.val ≤ 24 →
    π h + 1 ≤ π (h-i.val-j.val) + wheelCapacity M r i.val +
      wheelCapacity M (r+(h-j.val)) j.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
/-- Compatible positive phases for the wheels 30 and 42 do not compose
to a positive phase for 210: the combined sieve deletes actual slots. -/
theorem wheel39_separates_lcm_from_compatible_wheels :
    jointScreen24 30 39 10 ∧ jointScreen24 42 39 22 ∧
    10 % 6 = 22 % 6 ∧ ¬∃ r : Fin 210, jointScreen24 210 39 r.val := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · unfold jointScreen24
    decide +revert
  · unfold jointScreen24
    decide +revert
  · rintro ⟨r, hr⟩
    rcases wheel210_width39_certificate r with e | e
    · exact (Nat.not_lt_of_ge (hr 0 23 (by decide) (by decide))) e
    · exact (Nat.not_lt_of_ge (hr 1 2 (by decide) (by decide))) e

end Erdos855

#print axioms Erdos855.widthMinimal_wheel
#print axioms Erdos855.residue155_not_minimal
#print axioms Erdos855.width155_not_minimal
#print axioms Erdos855.wheel155_separates_joint_from_one_sided

#print axioms Erdos855.width39_not_minimal
#print axioms Erdos855.wheel39_separates_lcm_from_compatible_wheels
