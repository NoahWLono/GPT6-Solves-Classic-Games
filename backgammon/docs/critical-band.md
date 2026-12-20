# A binomial lower bound at the critical score

For the [standard match](frontier.md), the linear lower bound vanishes when the two distances \(n,m\) satisfy \(n=\rho m\). The following estimate covers that boundary. Throughout assume \(n,m\ge1\), \(1\le k\), \(N=\max(n,m)\le2^k\). The result uses optimal play, including the cube, on all fifteen checkers.

Write \(G_p(n,m)\) for the probability of accumulating \(n\) successes before \(m\) failures in independent trials with success probability \(p\). Pick \(1\le r\le\rho\) and set \(p=r/(r+1)\). Put
\[
 B_r(n,m)=r\sum_{j=1}^{m} G_p(n,j).
\]
Then
\[
 \boxed{14N F_k(n,m)\ \ge\ B_r(n,m)\
 \ge\ \theta(rm-n)+\theta(1-\theta)r\sqrt{m-1}
 \qquad(0\le\theta\le1).} \tag{1}
\]
[Lean match theorem](../DoubleSix/TiltCompare.lean), [quadratic comparison](../DoubleSix/TiltBand.lean). In particular, whenever \(n=\rho m\),
\[
 F_k(n,m)\ \ge\ \frac{\sqrt{m-1}}{56m}.
\]
This uses \(\theta=1/2\). Taking \(\theta=1/4\) still gives at least \(r\sqrt{m-1}/(224N)\) through \(n\le rm+r\sqrt{m-1}/2\).

There is a sharper bound by a single binomial mass at \(n=\rho m\):
\[
 F_k(n,m)\ \ge\ \frac1{14}
 {n+m-1\choose n}p^n(1-p)^{m-1},
 \qquad p=\frac{\rho}{1+\rho}.
\]
In fact, for \(m>0\),
\[
 B_r(n,m)=(rm-n)G_p(n,m)
 +n{n+m-1\choose n}p^n(1-p)^{m-1}. \tag{2}
\]
[Lean formula](../DoubleSix/TiltAtom.lean). At the critical score the mass equals \({n+m\choose n}p^n(1-p)^m\). Stirling's formula therefore gives a lower bound asymptotic to \(\frac1{14}\sqrt{(1+\rho)/(2\pi\rho m)}\) along exact critical scores. This asymptotic step is a paper argument. The bounds give no matching asymptotic upper bound on the match probability. In particular, if \(\rho=1\), symmetry gives exactly \(1/2\) there.

## The integrated race

Use \(G_p(0,m)=1\) and \(G_p(n,0)=0\) for \(n>0\). The ordinary recurrence is
\[
 (r+1)G_p(n,m)=rG_p(n-1,m)+G_p(n,m-1).
\]
For \(n,m>0\), telescoping this recurrence and using the definition of \(B=B_r\) give
\[
 B(n-1,m)-B(n,m)=G_p(n,m),\qquad
 B(n,m)-B(n,m-1)=rG_p(n,m).
\]
It follows that \(B\) has the same recurrence as \(G_p\), with sides \(B(0,m)=rm\) and \(B(n,0)=0\). The first differences are ordered because \(G_p\) decreases in \(n\) and increases in \(m\). Thus, for \(g=G_p(n,m)\),
\[
 \begin{aligned}
  B(n-j,m)&\ge B(n,m)+gj &&(0\le j\le n),\\
  B(n,m-j)&\ge B(n,m)-grj &&(j\ge0).
 \end{aligned}
\]
Here and below natural subtraction saturates at zero. The second inequality remains true beyond \(m\), and \(0\le B\le rm\). [Difference proof](../DoubleSix/TiltBank.lean). To verify (2), the expression \(rmG_p(n,m)-nG_p(n+1,m-1)\) has exactly the indicated recurrence and boundary values for \(m\ge1\). The difference of these two race probabilities counts exactly \(n\) successes in \(n+m-1\) trials.

## Transfer to the physical game

At each interior score change a tilted value \(x\) to \(B(n,m)+gx\). In the [personal-limit comparison](frontier.md#from-tilted-money-to-a-lower-bound) continuing wins have the same points, and the tilted loss is at least as large in points as the match loss. The inequalities above prove the two local tests in [Joint.priced](../DoubleSix/TiltLower.lean). A win ending the match costs at most \(rm+12N\le14N\), including the possible extra maximizing offer. The comparison proves
\[
 B(n,m)+g W_k(r)\le14N F_k(n,m)
\]
under the induction hypothesis at smaller scores. The hypothesis on \(r\) gives \(W_k(r)\ge0\). The argument only needs \(W_k(r)\ge0\) and \(W_0(r)\ge0\) at this cap.

For \(n\le m\) use the opening symmetry and score order. At the other boundary \(m=1\) the comparison with a Crawford game requires care. In the tilted game \(W_0\) only the first player can offer, at the centered unit cube. These are exactly the [post-Crawford rights](series.md). Add \(r\) to every terminal price. Losses then pay at most zero and wins pay \(r+j\), including passes. Thus the post-Crawford operator satisfies \(H((r+j)_j)\ge W_0(r)+r\ge r\).

Write \(P_n\) for the post-Crawford opening probability against one away. Inductively \(6P_n\ge p^n r\). Indeed \(p^j(r+j)\le r\) follows by induction from \(p(r+1)=r\). Hence \(6P_{n-j}\ge p^n(r+j)\) for \(j<n\). If \(j\ge n>0\), the same conclusion follows from \(p\le2/3,\ j\le6,\ r\le2\). Apply order and homogeneity of \(H\). Since Crawford has \(F_k(n,1)\ge P_n/2\), this suffices for \(B(n,1)=rp^n\). [Lean verification](../DoubleSix/TiltPost.lean). It also follows by taking roots that the post-Crawford decay base is at least \(\rho/(1+\rho)\).

## Proof of the curved estimate

Write \(d=rm-n,\ h=r\sqrt{(m-1)_+}\), and \(S(d,h,t)=td+t(1-t)h\). When \(d\le-h\) all such scores are nonpositive. When \(d\ge h\) the score is at most \(d\), and \(B\ge d\) by the first differences. This covers all boundary cases. Otherwise \(h>0\) and the largest score is attained at \(t=(d+h)/(2h)\), with value \(ht^2\).

For a one-point gain use the same slope at the next score, an improvement of \(t\). For a loss let \(y=r\) and \(h'\) be the new width. Then \(h(h-h')\le h^2-h'^2\le y^2\). We need only \(S(d-y,h',u)\ge S(d,h,t)-ty\). If the right side is nonpositive take \(u=0\). Otherwise \(ht>y\). Take \(u=t-y/(2h)\). Direct subtraction gives
\[
 S(d-y,h',u)-S(d,h,t)+ty
  =(t-u)^2h-u(1-u)(h-h')\ge0.
\]
The last inequality uses \(u(1-u)\le1/4\). Multiply the gain comparison by \(r\) and add the loss comparison. The first-order terms cancel, so induction using the recurrence for \(B\) proves (1). [Width payment](../DoubleSix/TiltCurve.lean).

## A necessary condition for every uniform geometric estimate

Suppose \(A,L,C\ge0\) and
\[
 F_{n+m}(n,m) A^n L^{m-1}\le C
 \qquad(n\ge0,\ m\ge1).
\]
Testing only this sufficient exponent cap is enough. Then
\[
                  \rho(A-1)\le1-L. \tag{3}
\]
Set \(K(i,j)=B_\rho(i,j+1)A^i L^j\) for nonnegative indices, zero for negative indices. The recurrence gives
\[
 (1+\rho)K(i,j)\ge \rho A K(i-1,j) + L K(i,j-1)
\]
including the edges. Sum over the diagonal \(i+j=s\). Its total is at least \(((\rho A+L)/(\rho+1))^s\) since \(K(0,0)=\rho\ge1\). But (1) and the assumed ceiling give at most \(14C(s+1)^2\). Taking \(s=3d\) and applying Bernoulli's inequality to the \(d\)-th power rules out a base greater than one. [Diagonal proof](../DoubleSix/TiltDiagonal.lean), [obstruction](../DoubleSix/TiltNecessary.lean).

For \(A=q^V,\ L=q^{-U},\ q>1,\ V>0\), Bernoulli on both powers implies \(\rho q V\le U\). Together with the [sufficiency theorem](frontier.md), this proves **exact equivalence**
\[
 \exists q>1,\quad\forall k>0,n,m,\quad
 F_k(n,m)q^{Vn}\le q^{U(m-1)_+}
 \quad\Longleftrightarrow\quad U/V>\rho.
\]
A constant prefactor cannot rescue the bound at equality.

## Reproduction

```sh
LEAN_NUM_THREADS=1 lake build DoubleSix.TiltAtom DoubleSix.TiltNecessary
make test-critical
python3 src/critical.py 2100 2000 --assume 21/20
```

The numerical reader computes \(r\,\mathbb{E}[(m-L_n)_+]\) where \(L_n\) counts failures before success \(n\). It uses integer Horner evaluation of the negative binomial sum in \(m\) steps, or the one-term identity at equality. Tests compare to the separate two-dimensional recurrence, first differences and (2). [Output](../benchmarks/critical.txt). The example at \(r=21/20\) is **conditional**. No lower bound greater than one on \(\rho\) is known here. The unconditional \(r=1\) comparison is included for inspection. The earlier [half fair race](envelope.md) already gives a stronger unconditional lower bound than substituting one in this sum.
