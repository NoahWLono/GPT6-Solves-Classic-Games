# Numerical bounds for the standard match rate

The quantity tabulated is \(S(x,1)=\lim_m-\log F(n_m,m)/m\) when \(n_m/m\to x\), in natural logarithms per point needed by the opponent. All comparisons are for the fresh standard fifteen-checker opening with a sufficient cap. [Rate theorem](rate.md). The table gives bounds on the limit only. Estimating a particular short match from those exponents alone can be very inaccurate.

| Limiting ratio | Lower | Upper | Lower certificate |
|---:|---:|---:|---|
| 1 | 0 | 0 | Zero set |
| 1.1 | \(2.8818\cdot10^{-24}\) | 0.00238186 | Split |
| 1.2 | 0.00001419 | 0.00910348 | 2000, 1707 |
| 1.3 | 0.00016950 | 0.01962108 | 390, 316 |
| 1.5 | 0.00135954 | 0.05033879 | 96, 70 |
| 2 | 0.00943017 | 0.16989904 | 31, 18 |
| 3 | 0.04456441 | 0.52324815 | 27, 15 |
| 10 | 0.42392466 | 4.27362192 | 16, 5 |
| 1000 | 107.61627498 | 685.93207263 | Post-Crawford |

[Full precision and selected certificates](../benchmarks/decay.txt). The bounds leave substantial uncertainty about actual rates.

## Lower bounds by necessary inequalities

Suppose for some finite constant \(C\) we have
\[
 F(n,m)e^{an-bm}\le C\qquad(n\ge0,\ m\ge1).
\]
Scale both distances by the same integer and pass to the limit. This gives \(an-bm\le S(n,m)\), hence the same bound with **two** in place of \(C\). This also proves the converse. [Lean](../DoubleSix/RateEnvelope.lean).

For a geometric plan indexed by \(A,B\) the usable rate line is
\[
    x\log((A+1)/A)+y\log(B/(B+1)).
\]
The enforced score inequality has \(m-1\) as the exponent of the loss price, so it implies the required bound at \(m\). All 68 [first](concentration.md) and 87 [split](split.md) certificates are checked before taking the maximum.

The [post-Crawford base](series.md) \(t\) gives another lower bound. Put \(U=tx/(x+y),V=y/(x+y)\) for positive \(x,y\). If \(U>1\), the pair \((U,V)\) succeeds since \(V=1-U/t\). If \(U\le1\), its logarithmic line is nonpositive. Using \(t^6\ge2\) bounds \(S\) below by
\[
 x\left(\frac{\log 2}{6}+\log\frac{x}{x+y}\right)+y\log\frac{y}{x+y}.
\]
This comparison works well at very large ratios.

## Upper bound by a point race

Take \(0<r\le\rho\). For every successful pair of bases \((A,L)\) we know \(r A+L\le r+1\). This also holds at the flat pair. By the tangent bound \(\log z\le z-1\), the maximum of \(x\log A+y\log L\) subject to that single condition, with positive bases, occurs at
\[
 U=\frac{(r+1)x}{r(x+y)},\qquad V=\frac{(r+1)y}{x+y}.
\]
Indeed apply the bound to \(A/U\) and \(L/V\), then multiply by \(x,y\) and sum. Thus \(S(x,y)\le x\log U+y\log V\). The numerical table takes the unconditional \(r=1\), giving the relative entropy of the corresponding Bernoulli proportion against a fair coin multiplied by \(x+y\). For \(x\le y\) we already know the answer is zero. [Lean bounds](../DoubleSix/RateEntropy.lean), [log](../benchmarks/rate-entropy.txt).

## Reproduction and numerical trust

```sh
make test-decay
python3 src/decay.py 11/10 3/2 2 1000 --digits 28
LEAN_NUM_THREADS=1 lake build DoubleSix.RateEntropy
```

The [reader](../src/decay.py) computes both endpoints with integers. To evaluate a logarithm, first use reciprocation and powers of two to put its argument \(u\) in \([1,2]\). For \(z=(u-1)/(u+1)\in[0,1/3]\), use
\[
  \log u=2\sum_{d\text{ odd},\,d>0} z^d/d.
\]
Enclose each successive power in scaled integer units by downward and upward division. The unprocessed tail from odd \(d\) onwards is at most \(9 z^d/(4d)\). When the upper endpoint of the scaled power is at most one, use this tail bound. Every displayed decimal is rounded outwards. The [tests](../tests/test_decay.py) include independent exact rational sums, binary reduction and precision checks. These directed numerical calculations rely on Python execution. Lean checks the underlying analytical inequalities and the separate rational algorithm in [RateSolve](rate-grid.md).
