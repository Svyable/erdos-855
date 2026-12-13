# Erdős #855: one residue for both endpoints

This is a necessary condition for a **minimum-width violation at a fixed common cutoff**. It is not a resolution of Erdős #855, or a claim that a given window of either excluded width cannot violate. At the cutoff itself no shorter window has to be tested.

Let `W(M,r,d)` count the integers coprime to `M` in `(r,r+d]`. Given a minimum violation of width `h`, cutoff `N`, and a modulus whose prime factors are at most `N`, `widthMinimal_wheel` proves there is **one** phase `r<M` such that every positive allowed trim `(i,j)` obeys:

`π(h)+1 ≤ π(h−i−j)+W(M,r,i)+W(M,r+h−j,j)`.

The same `r` works for all left/right splits. Taking separate capacity maxima would lose this constraint.

* **Bilateral vs one-sided:** at (h=155) and (M=210), phase 102 passes both one-sided trims at every depth 1–24, but fails the split (3,4). The splits (0,7), (7,0), (3,4) exclude all phases. By periodicity these same splits rule out every (h=155+210k) when `N≥7`, `N+7≤h`, and `π(h)−π(h−7)≥2`.
* **Combined wheel vs separately compatible wheels:** at (h=39), phases (10 mod 30) and (22 mod 42) pass **all** bilateral trims of total depth up to 24. They even agree modulo 6 and are realized together by residue 190 modulo 210. But there is no viable phase modulo 210: the trims (0,23) and (1,2) exclude all phases. This is a loss of coprime slots after combining wheels, not just incompatible congruences.

The controls are ordinary kernel `decide` computations, not native evaluation. The dedicated workflow runs both source files with warnings fatal, verifying all six new target axiom lines and the seven prior ones. Originality beyond the local repository is not claimed.

## Reproduce

```sh
lake exe cache get Mathlib.NumberTheory.PrimeCounting Mathlib.Order.Filter.AtTopBot.Prod
mkdir -p .lake/build/lib/lean/Erdos855RH
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Erdos855RH/PackingScreen.olean Erdos855RH/PackingScreen.lean
lake env lean -DwarningAsError=true Erdos855RH/WheelScreen.lean
```
