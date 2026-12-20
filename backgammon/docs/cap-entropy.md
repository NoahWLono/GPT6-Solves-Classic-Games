# An entropy bound for capped matches

At a fresh game before Crawford, \(F_k(n,m)\) is the chance of winning for player zero needing \(n>0\) points against an opponent needing \(m>0\). Both players use the standard opening and all fifteen checkers. Let the largest cube be \(2^k\). The same formula may be used with a different cap at each pair of scores.

Write \(D=3\cdot2^k\), \(R=D\) and \(Q=25/24\). In the special case of cubeless play (\(k=0\)), set \(R=5D,\ Q=8/7\). For \(n\ge R\) put \(a=n-R\). For **every** \(0\le w\le1\) with \(1+w\le Q^D\),

\[
 \boxed{\quad F_k(n,m)^D(1+w)^a(1-w)^m\le 1.\quad}
\]

Choose \(w=\max(0,\min(Q^D-1,(a-m)/(a+m)))\) to minimize the upper bound. For \(D\ge24\) the upper restriction is automatic by Bernoulli's inequality. When \(a>m\) and the restriction does not bind, this is the familiar binary relative entropy expression
\[
 F_k(n,m)\le \exp\left\{-\frac{a+m}{D}\,
     \mathrm{KL}\left(\frac{a}{a+m}\,\middle\|\,\frac12\right)\right\}.
\]
No independence assumption on the point amounts or equilibrium policies is made. For example, a fixed proportional deficit forces an exponentially small upper bound in \((n+m)/D\) if \(D=o(n+m)\). For an unrestricted tournament cube with a cap sufficient for all legal offers, the shift \(R\) can consume the entire deficit. See the separate [standard match rate theorem](rate.md) for that setting.

## Finite examples

All percentages below are upper bounds for the side with more points to go. Each entry in the first numerical column has a [kernel proof](../DoubleSix/HeatFigures.lean) using integer products. The second column uses [independent integer cross multiplication](../benchmarks/cap-bounds.txt), rounded up here for readability.

| Cube limit | 10,900 against 10,000 | 109,000 against 100,000 |
|---:|---:|---:|
| 2 | 4.123% | \(9.721\cdot10^{-13}\%\) |
| 4 | 20.734% | 0.00001007% |
| 8 | 46.486% | 0.03241% |

The numbers do not imply any monotonicity in the cap. They come from separate proofs of one-sided inequalities.

## Proof

**One-game comparison.** In the interior \(n,m>D\) all offers allowed by the cap and ownership are live. Use the [opening operator](heat.md) \(H_k\) with prizes \(A^j\) on winning \(j\) and \(B^j\) on losing \(j\), where \(A\ge1,\ 0\le B\le1\), and \(A^D+B^D\le2\). For a nonnegative base \(c\), the sequence \(c^i\) has nondecreasing first differences because the second differences equal \(c^i(c-1)^2\). Its graph lies below the chord from 0 to \(D\). With \(r=(A^D-1)/D\) the two prize schedules are therefore bounded by \(1+rj\) and \(1-rj\) respectively. The fair signed price of a game before rolling the opening dice is zero by exchange. Monotonicity and affine equivariance bound the price of this exponential test by 1. This argument includes the price of passing.

**Scores.** Induct on \(n+m\) to prove \(F_k(n,m)A^nB^m\le A^R\), requiring also \(A\le Q\). In the interior, rescale the children by \(A^nB^m\) and apply the preceding test. For \(n\le D\) use \(F_k\le1\). For \(m\le D\) use the [24,12 integer plan](../DoubleSix/StakeCatalog.lean) when \(k>0\). It gives \(F_k(n,m)(25/24)^n\le(13/12)^{m-1}\le(25/24)^{2m}\). For \(k=0\), the [fair single-game bound](../DoubleSix/HeatBound.lean) gives \(F_k(n,m)Q^n\le2^m\le Q^{6m}\). In either case one may decrease the base to \(A\) by \(F_k\le1\) and exponent comparison. Also \(AB\le1\) by the chord inequality at one. Hence \(F_k(n,m) A^nB^m\le A^R\) on this last edge too.

**Elimination.** Choose positive \(D\)-th roots of \(1+w,1-w\) for \(A,B\), allowing \(B=0\) at the endpoint. Cancel \(A^R\) and take \(D\)-th powers. For rational \(w=p/q\), testing an upper bound \(u/v\) reduces to two integer comparisons, one for admissibility and one for the price
\[
 v^D q^{a+m} \le u^D (q+p)^a(q-p)^m .
\]
The kernel proofs use this test directly. The Python query takes an outward-rounded power product, then one cube root and \(k\) square roots by integer arithmetic. It intersects with the score-order bound of \(1/2\) when applicable. Its cost grows logarithmically in the scores at fixed arithmetic precision apart from the lengths of the input and output integers.

| Step | Checked source |
|---|---|
| Chord and opening price | [HeatChord](../DoubleSix/HeatChord.lean) |
| Score propagation | [HeatCone](../DoubleSix/HeatCone.lean) |
| Crawford and small-score cases | [HeatEdge](../DoubleSix/HeatEdge.lean) |
| Root elimination and rational test | [HeatEntropy](../DoubleSix/HeatEntropy.lean) |
| Integer kernel examples | [HeatFigures](../DoubleSix/HeatFigures.lean) |
| Query and independent cross-check | [cap_bounds.py](../src/cap_bounds.py), [tests](../tests/test_cap_bounds.py) |

```sh
lake build DoubleSix.HeatFigures
make test-cap-bounds
python3 src/cap_bounds.py 10900 10000 --cap 2
python3 src/cap_bounds.py 109000 100000 --cap 8 --digits 25
```

## A direct exponential form

For \(x=n-m-R\ge0\) and \(t=n+m-R\), the following additional estimate holds at every cap:
\[
 F_k(n,m)\le \exp\left[-{x\over2}\min\left({x\over Dt},{1\over25}\right)\right].
\]
Indeed choose \(u\) equal to the minimum. Then \(uD\le1\), so \(A=\exp(u-Du^2/2)\) lies in \([1,Q]\), and \(B=\exp(-u-Du^2/2)\le1\). The inequality \(\cosh(Du)\le\exp((Du)^2/2)\) gives \(A^D+B^D\le2\). The score bound now gives exponent \(-ux+Du^2t/2\le-ux/2\). [Kernel proof](../DoubleSix/HeatExponential.lean). Its [window consequence](../DoubleSix/HeatWindow.lean) is useful even when a constant-factor loss in the exponent is affordable.
