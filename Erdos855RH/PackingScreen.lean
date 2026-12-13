import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Filter.AtTopBot.Prod

open scoped Nat.Prime

namespace Erdos855

noncomputable def indexedPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime i

lemma indexedPrime_le_iff (i x : ℕ) : indexedPrime i ≤ x ↔ i < π x := by
  have hpr : Nat.Prime (indexedPrime i) := Nat.prime_nth_prime i
  have hpre : π' (indexedPrime i) = i := Nat.primeCounting'_nth_eq i
  have hcount : π (indexedPrime i) = i + 1 := by
    rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ_eq_succ_count hpr]
    exact congrArg (· + 1) hpre
  constructor
  · intro hx
    have h := Nat.monotone_primeCounting hx
    omega
  · intro h
    by_contra hn
    have hx : x + 1 ≤ indexedPrime i := by omega
    have hb := Nat.monotone_primeCounting' hx
    rw [← Nat.primeCounting_eq_primeCounting'_succ, hpre] at hb
    omega

theorem eventual_packing_iff :
    (∃ N : ℕ, ∀ x y : ℕ, N ≤ x → N ≤ y → π (x+y) ≤ π x + π y) ↔
      (∃ K : ℕ, ∀ i k : ℕ, K ≤ i → K ≤ k →
        indexedPrime (i+k) - indexedPrime i + 1 ≥ indexedPrime k) := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun i k hi hk => ?_⟩
    have hip : i + 2 ≤ indexedPrime i := Nat.add_two_le_nth_prime i
    have hkp : k + 2 ≤ indexedPrime k := Nat.add_two_le_nth_prime k
    have h := hN (indexedPrime i - 1) (indexedPrime k - 1) (by omega) (by omega)
    rw [Nat.primeCounting_sub_one, Nat.primeCounting_sub_one] at h
    change π _ ≤ π' (Nat.nth Nat.Prime i) + π' (Nat.nth Nat.Prime k) at h
    rw [Nat.primeCounting'_nth_eq, Nat.primeCounting'_nth_eq] at h
    have h' : ¬ indexedPrime (i+k) ≤ indexedPrime i - 1 + (indexedPrime k - 1) := by
      rw [indexedPrime_le_iff]
      omega
    omega
  · rintro ⟨K, hK⟩
    refine ⟨indexedPrime K, fun x y hx hy => ?_⟩
    have hix := (indexedPrime_le_iff K x).mp hx
    have hky := (indexedPrime_le_iff K y).mp hy
    have hp := hK (π x) (π y) (by omega) (by omega)
    have hpx : x < indexedPrime (π x) := by
      apply Nat.lt_of_not_ge
      change ¬ indexedPrime (π x) ≤ x
      rw [indexedPrime_le_iff]
      omega
    have hpy : y < indexedPrime (π y) := by
      apply Nat.lt_of_not_ge
      change ¬ indexedPrime (π y) ≤ y
      rw [indexedPrime_le_iff]
      omega
    have hpy2 : 2 ≤ indexedPrime (π y) := by
      have ht := Nat.add_two_le_nth_prime (π y)
      exact (Nat.le_add_left 2 (π y)).trans ht
    by_contra hn
    have hs := (indexedPrime_le_iff (π x + π y) (x+y)).mpr (by omega)
    omega

open Filter

/-- The left-hand side is exactly the Formal Conjectures statement. -/
theorem formalConjectures_packing_iff :
    (∀ᶠ (xy : ℕ × ℕ) in atTop ×ˢ atTop, π (xy.1 + xy.2) ≤ π xy.1 + π xy.2) ↔
      (∃ K : ℕ, ∀ i k : ℕ, K ≤ i → K ≤ k →
        indexedPrime (i+k) - indexedPrime i + 1 ≥ indexedPrime k) := by
  rw [prod_atTop_atTop_eq, eventually_atTop_prod_self]
  exact eventual_packing_iff

def WidthMinimal (N x h : ℕ) : Prop :=
  N ≤ x ∧ N ≤ h ∧ π x + π h < π (x+h) ∧
    ∀ x' h' : ℕ, N ≤ x' → N ≤ h' → h' < h → π (x'+h') ≤ π x' + π h'

lemma count_step (a : ℕ) :
    π (a+1) = π a + if Nat.Prime (a+1) then 1 else 0 :=
  Nat.count_succ Nat.Prime (a+1)

theorem widthMinimal_edges {N x h : ℕ} (hw : WidthMinimal N x h) (hN : N < h) :
    π (x+h) = π x + π h + 1 ∧ ¬Nat.Prime h ∧ Nat.Prime (x+1) ∧ Nat.Prime (x+h) := by
  rcases hw with ⟨hx, _, hv, hm⟩
  have hh : h - 1 + 1 = h := by omega
  have hrw : x + (h - 1) + 1 = x+h := by omega
  have hlw : (x+1) + (h-1) = x+h := by omega
  have hr := hm x (h-1) hx (by omega) (by omega)
  have hl := hm (x+1) (h-1) (by omega) (by omega)
  rw [hlw] at hl
  have cs := count_step (x + (h-1))
  rw [hrw] at cs
  have ch := count_step (h-1)
  rw [hh] at ch
  have cl := count_step x
  by_cases hpr : Nat.Prime h <;> by_cases hpl : Nat.Prime (x+1) <;>
    by_cases hpq : Nat.Prime (x+h) <;> simp_all <;> omega

/-- At a minimum violating width: both ends together must pay
one more prime than the loss of the initial prime count. -/
theorem widthMinimal_trim {N x h i j : ℕ} (hw : WidthMinimal N x h)
    (hij : 0 < i+j) (hroom : N+i+j ≤ h) :
    π x + π h + 1 ≤ (π (x+i) + π (h-i-j)) +
      (π (x+h) - π (x+h-j)) := by
  rcases hw with ⟨hx, _, hv, hm⟩
  have hit := hm (x+i) (h-i-j) (by omega) (by omega) (by omega)
  have he : x+i+(h-i-j) = x+h-j := by omega
  rw [he] at hit
  have hp : π (x+h-j) ≤ π (x+h) :=
    Nat.monotone_primeCounting (Nat.sub_le _ _)
  omega

lemma count_step_prime {a : ℕ} (ha : Nat.Prime (a+1)) :
    π (a+1) = π a + 1 := by simpa [ha] using count_step a

lemma prime_mod_three_ne_zero {p : ℕ} (hp : Nat.Prime p) (h : 3 < p) : p % 3 ≠ 0 := by
  intro hh
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr hh : 3 ∣ p) with e | e <;> omega

lemma lower_twin_mod_three {p : ℕ} (hp : Nat.Prime p) (h' : Nat.Prime (p+2))
    (h : 3 < p) : p % 3 = 2 := by
  have h₀ := prime_mod_three_ne_zero hp h
  have h₂ := prime_mod_three_ne_zero h' (by omega)
  omega

/-- An odd-composite minimum width preceded two positions earlier by a prime
must be a multiple of three, provided both end triples can be trimmed. -/
theorem widthMinimal_three_dvd_of_prime_sub_two {N x h : ℕ} (hw : WidthMinimal N x h)
    (hN : 5 ≤ N) (hh : N+3 ≤ h) (hq : Nat.Prime (h-2)) : 3 ∣ h := by
  have E := widthMinimal_edges hw (by omega)
  have xp := hw.1
  have hleftOdd := Nat.odd_iff.mp (E.2.2.1.odd_of_ne_two (by omega))
  have hrightOdd := Nat.odd_iff.mp (E.2.2.2.odd_of_ne_two (by omega))
  have hlmid : ¬Nat.Prime (x+2) := by
    intro hp
    have hh' := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  have hrmid : ¬Nat.Prime (x+h-1) := by
    intro hp
    have hh' := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  have hqh : h-3+1 = h-2 := by omega
  have hgain := count_step_prime (show Nat.Prime (h-3+1) by simpa only [hqh] using hq)
  rw [hqh] at hgain
  have hg := Nat.monotone_primeCounting (show h-2 ≤ h by omega)
  have le := widthMinimal_trim (i:=3) (j:=0) hw (by omega) (by omega)
  have re := widthMinimal_trim (i:=0) (j:=3) hw (by omega) (by omega)
  simp only [Nat.sub_zero, Nat.add_zero, Nat.sub_self] at le re
  have hlstep := count_step_prime E.2.2.1
  have hlmid' := count_step (x+1)
  rw [show x+1+1 = x+2 by omega] at hlmid'
  simp [hlmid] at hlmid'
  have hl : Nat.Prime (x+3) := by
    by_contra hn
    have hlast := count_step (x+2)
    rw [show x+2+1 = x+3 by omega] at hlast
    simp [hn] at hlast
    omega
  have z₁ : x+h-3+1 = x+h-2 := by omega
  have z₂ : x+h-2+1 = x+h-1 := by omega
  have z₃ : x+h-1+1 = x+h := by omega
  have hrstep := count_step (x+h-1)
  rw [z₃] at hrstep
  simp [E.2.2.2] at hrstep
  have hrmid' := count_step (x+h-2)
  rw [z₂] at hrmid'
  simp [hrmid] at hrmid'
  have hr : Nat.Prime (x+h-2) := by
    by_contra hn
    have hlast := count_step (x+h-3)
    rw [z₁] at hlast
    simp [hn] at hlast
    omega
  have ml := lower_twin_mod_three E.2.2.1 (show Nat.Prime (x+1+2) by exact hl)
    (by omega)
  have mr := lower_twin_mod_three hr (show Nat.Prime (x+h-2+2) by rw [show x+h-2+2 = x+h by omega]; exact E.2.2.2)
    (by omega)
  exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)

theorem widthMinimal_odd {N x h : ℕ} (hw : WidthMinimal N x h)
    (hN : 3 ≤ N) (hh : N < h) : Odd h := by
  have E := widthMinimal_edges hw hh
  have hleftOdd := Nat.odd_iff.mp (E.2.2.1.odd_of_ne_two (by have := hw.1; omega))
  have hrightOdd := Nat.odd_iff.mp (E.2.2.2.odd_of_ne_two (by have := hw.1; omega))
  exact Nat.odd_iff.mpr (by omega)

/-- An exact transfer: for each cutoff, it suffices to check the cutoff
width and the indicated sieve-surviving widths. -/
theorem cutoff_iff_screened (N : ℕ) (hN : 5 ≤ N) :
    (∀ x h : ℕ, N ≤ x → N ≤ h → π (x+h) ≤ π x + π h) ↔
    (∀ x h : ℕ, N ≤ x → N ≤ h →
      (h=N ∨ (Odd h ∧ ¬Nat.Prime h ∧ (N+3 ≤ h → Nat.Prime (h-2) → 3 ∣ h))) →
      π (x+h) ≤ π x + π h) := by
  refine ⟨fun H x h hx hh _ => H x h hx hh, ?_⟩
  intro H x h hx hh
  by_contra hn
  classical
  let P (w : ℕ) := N ≤ w ∧ ∃ z : ℕ, N ≤ z ∧ π z + π w < π (z+w)
  have hp : ∃ w, P w := ⟨h, hh, x, hx, by omega⟩
  obtain ⟨hp1, z, hz, hv⟩ := Nat.find_spec hp
  have hw : WidthMinimal N z (Nat.find hp) :=
    ⟨hz, hp1, hv, fun z' w' hz' hw' hwlt => by
      by_contra hbad
      have hb : P w' := ⟨hw', z', hz', by omega⟩
      have hk := Nat.find_min' hp hb
      omega⟩
  have hsieve : Nat.find hp = N ∨
      (Odd (Nat.find hp) ∧ ¬Nat.Prime (Nat.find hp) ∧
        (N+3 ≤ Nat.find hp → Nat.Prime (Nat.find hp-2) → 3 ∣ Nat.find hp)) := by
    by_cases he : Nat.find hp = N
    · exact Or.inl he
    · have hstrict : N < Nat.find hp := by omega
      exact Or.inr ⟨widthMinimal_odd hw (by omega) hstrict, (widthMinimal_edges hw hstrict).2.1,
        fun hlarge hprime => widthMinimal_three_dvd_of_prime_sub_two hw hN hlarge hprime⟩
  have hnot := H z (Nat.find hp) hz hp1 hsieve
  omega

end Erdos855

#print axioms Erdos855.eventual_packing_iff
#print axioms Erdos855.formalConjectures_packing_iff
#print axioms Erdos855.widthMinimal_edges
#print axioms Erdos855.widthMinimal_trim
#print axioms Erdos855.widthMinimal_three_dvd_of_prime_sub_two
#print axioms Erdos855.widthMinimal_odd
#print axioms Erdos855.cutoff_iff_screened
