# Erdős 855: a minimal-window sieve and packing equivalence

This package gives two unconditional reformulations of the eventual second
Hardy–Littlewood conjecture. It does **not** resolve the conjecture.

* `formalConjectures_packing_iff` has the exact Formal Conjectures filter
  statement on the left. On the right, for all sufficiently large index and
  rank cutoffs, the span of the \(k+1\) consecutive primes beginning at
  \(p_i\), counted with endpoints, is at least \(p_k\) (zero-indexed).
* `cutoff_iff_screened` works at each common cutoff \(N\ge5\). It suffices to
  test width \(N\) and odd composite widths \(h>N\). For \(h\ge N+3\), if
  \(h-2\) is prime then only \(3\mid h\) need be tested. The minimum
  violating interval would have exactly \(\pi(h)+1\) primes, one at each
  endpoint; its first and last three entries must each contain an odd twin
  pair when \(h-2\) is prime. Their modulo-three constraints give the sieve.
  The more general joint edge-deletion inequality is `widthMinimal_trim`.

The consecutive-prime perspective is a packaging reformulation, not a claim of
priority. Hensley–Richards' classical fixed-width construction shows that the
prime-tuples conjecture contradicts eventual subadditivity; see the source
context in [Chahal–Elma–Fellini–Vatwani–Vo](https://arxiv.org/abs/2503.02766).
Their implication requires the outside prime-tuples input to realize the
admissible tuples. Nothing here supplies that input.

## A null model, not an arithmetic conclusion

For a dyadic block \([X,2X]\), let each site be independently marked with
probability \(1/\log X\), and compare each window of width \(h\) to the
actual threshold \(k=\pi(h)+1\). At \(h\sim c\log X\), the binomial tail
probability is \(X^{-c+o(1)}\). A union bound over all windows gives no exceedance
with probability tending to one when \(c>1\); the disjoint windows give at least
one with probability tending to one when \(c<1\).

More precisely write \(u=\log X\), \(t=\log u\), and use
\(h=\lfloor u(1+(\log t+s)/t)\rfloor\) for fixed \(s\).
The log probability is
\[
-u-s\,u/t+O\!\left(u(\log t)^2/t^2\right).
\]
Indeed write \(\lambda=h/u\). The log binomial mass at \(k\) is
\(-k(\log(k/\lambda)-1)+O(k^2/h+\lambda+\log k)\); the higher masses
sum to a factor \(1+O(1/k)\). Insert
\(\pi(h)=h/\log h+h/(\log h)^2+O(h/(\log h)^3)\).
The same display holds uniformly in starting position if first removing
multiples of primes up to \((1-\varepsilon)\log h\) for fixed
\(0<\varepsilon<1\), then independently marking the surviving sites with
probability \(1/(\rho u)\), where \(\rho\) is the surviving density in one
period. The period is \(\le h^{1-\varepsilon/2}\) eventually, so
every window has \(\rho h+O(h^{1-\varepsilon/2})\) sites; the resulting
falling-factorial error is \(O(u\log t/t^2)\). These are written conclusions
for independent models, not Lean declarations and not claims about primes.
See [Granville–Lumley](https://arxiv.org/abs/2009.05000) for the role of
arithmetic in prime-count extreme values.

For actual primes let \(M_j=\sum_{X\le x\le2X}
\binom{\pi(x+h)-\pi(x)}{j}\). An exact flip on any unbounded width
schedule is \(M_k>0\). A sufficient bound on multiplicity is
\(M_k-kM_{k+1}\), since pointwise
\(\mathbf1_{a\ge k}\ge\binom ak-k\binom a{k+1}\) for \(k\ge1\).
No fixed-tuple asymptotic supplies this growing-rank input.

## Reproduce

```sh
lake exe cache get Mathlib.NumberTheory.PrimeCounting Mathlib.Order.Filter.AtTopBot.Prod
lake env lean -DwarningAsError=true Erdos855RH/PackingScreen.lean
```

Seven exported target audits print the standard three axioms. The workflow does
not audit the repository’s separate RH variant proof closure.
