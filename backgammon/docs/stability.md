# A root test for a common post-Crawford policy

The [period theorem](periods.md) applies directly to the full standard opening and does not require policy stability.

Can a finite score search be guaranteed to find a policy that works forever? Here is one sufficient condition. It uses a single one-game problem with exponential rewards and does not assume convergence of a neural or iterative approximation. See [the series calculation](series.md) for definitions and the independently certified one-checker solution.

## Theorem

Use the finite, uniformly stopping one-game operator \(H\), \(W_n(j)=P_{n-j}\), and \(t\ge1\) with \(H((t^j)_j)=1\). Suppose

1. The algebraic degree of \(t\) over the rationals is six.
2. One pure positional optimal pair at the root has positive probability of a one-point trailer award.

Then a single pair of policies works at all sufficiently high scores. This covers all live boards, conditional post-roll choices and cube responses for the one-away family, including the analogous Crawford calculation. Furthermore \(t^nP_n\) tends geometrically to a positive constant and \(P_{n-1}/P_n\to t\). The six-window certificate search with this root policy eventually succeeds.

The hypotheses hold for **one original checker**. The [independent polynomial test](../scripts/degree.py) reduces the primitive integer sextic to coefficients \(37,30,29,32,9,0,43\) in ascending order modulo 59 and [excludes every monic factor](../benchmarks/post-degree.txt) of degrees one, two and three. A reducible sextic would have such a factor. Its degree is preserved on reduction, so Gauss's lemma gives irreducibility over the rationals. The certified opening coefficient for one point is positive (about 0.32685755). This supplies a qualitative existence proof independent of the observed threshold 33. The hypotheses for **fifteen original checkers** have not been verified.

## Proof

For a fixed pure pair write \(q_j\) for the probability of a trailer win worth \(j\) points. This is rational by the transient linear system. Put \(c_j=q_jt^j\), so the pair has price \(c\cdot v\) for awards \(t^j v_j\). Any two such lists with equal total mass at the root have the same probabilities. In fact \(\sum(q_j-q'_j)t^j=0\) has no constant term. Divide by \(t>0\) to get a polynomial of degree at most five. By the first assumption it must vanish identically.

Fix one optimal trailer strategy at the root, then use pure positional minimizing replies for the scaled rewards. Each resulting form bounds \(G(v)=H((t^jv_j)_j)\) below. Its mass \(\sigma=\sum c_j\) is at least one by root security. Likewise an optimal leader at the root and pure maximizing replies give upper forms of mass at most one. These are finite lists. Even if replies do not individually secure the root value against other strategies, every mass-one form has \(c_1>0\) by the preceding polynomial argument.

Let \(L=t^{-5}\). Choose \(0<a\le1\) bounded above by each of the following positive numbers over the finite lists, ignoring inapplicable entries.

* \(c_1\) if \(\sigma=1\).
* \(L(\sigma-1)\) if \(\sigma>1\).
* \(1-\sigma\) if \(\sigma<1\).

For \(L\le l\le v_j\le u\le1\), comparison with those two forms gives

\[
 l+a(v_1-l)\ \le\ G(v)\ \le\ u-a(u-v_1).
\]

At equality of masses retain the first-coordinate contribution alone after subtracting the constant endpoint. Otherwise the slack at the constant endpoint is at least \(L(\sigma-1)\) from below or \(u(1-\sigma)\) from above. This pays for the indicated displacement. [Exposure](../DoubleSix/Exposure.lean) and [Mass](../DoubleSix/Mass.lean) verify the finite minimum argument and inequalities.

Now \(x_n=t^nP_n\in[L,1]\) and \(x_{n+6}=G((x_{n+6-j})_j)\). A six-term window contained in \([l,u]\) stays inside it. During the next six steps each new term lies in

\[
 [\,l+a^6(x_{n+5}-l),\ u-a^6(u-x_{n+5})\,].
\]

Indeed the displacement at the first new term is at least the fraction \(a\) of the preceding displacement from either endpoint. Repeat, using the old interval throughout. The new width is \((1-a^6)(u-l)\). Iteration gives nested intervals with widths \((1-a^6)^k(1-L)\), each bounding the entire remaining tail. This proves the convergence claims. [Span](../DoubleSix/Span.lean) checks the block estimate and [Flat](../DoubleSix/Flat.lean) checks eventual inclusion in arbitrarily narrow intervals.

Finally freeze a greedy root pair at every decision. Each one-step comparison, including conditional replies and moves, compares two nonnegative rational forms in the award vector. A tie at \((t^j)_j\) is an identity by the same degree argument. Every strict comparison persists at sufficiently high scores since \(t^nW_n(j)=t^j x_{n-j}\) approaches the same positive multiple of \(t^j\). There are only finitely many tests. [Stabilize](../DoubleSix/Stabilize.lean) proves this last step directly from interval inequalities, with no use of a floating-point limit. The fixed policy therefore satisfies all Bellman conditions on a tail. The six-window test then supplies a finite certificate once its seeds lie in this tail. The argument also applies to choosing the Crawford policy at the exponential vector since its continuation inputs are the same \(W_n\).

The numerical degree computation, the rational polynomial comparison argument and the conversion of game strategies to the lists of response forms are outside the Lean files cited here. The Lean results explicitly quantify over an opening law and witnesses to those hypotheses. Degree six is sufficient, and a direct strict-comparison and exposure check can replace it. Neither hypothesis is being claimed necessary.
