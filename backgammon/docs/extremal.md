# Certifying an extremal solution of the unlimited money equations

**Theorem.** For each of the two money scoring modes of standard backgammon, the least and greatest real solutions of the normalized Bellman equations have finite rational certificates, and there is a total computable algorithm that returns both, with their certificates. The algorithm can therefore decide whether the two agree and whether the normalized real solution is unique. This theorem gives no feasible bound for doing that on the full game.

The inputs fix Jacoby on or off. Use the standard fifteen-checker board, with perspective fixed to one player and two possible rollers. Store a coordinate for each board, roller and right in {center, owned by 0, owned by 1}. Use the [normalized operator F and personal-limit interpretation](unlimited.md). It is continuous and monotone. The two extremal solutions coincide with the bounds attained in the limit of finite personal restrictions. Their coordinates are rational by the [rational projection proof](../DoubleSix/Germ.lean). The following certificate does not assume invertibility of any selected transition matrix or uniqueness of the fixed point. It exploits piecewise affinity in a single direction.

## What the checker reads

For the lower solution provide rational tables a and w, and a nonnegative integer n. Write T = F. For the upper solution use T(x) = −F(−x) throughout, then negate the certified answer. In either orientation require

1. T(a) = a.
2. In each coordinate w < a, w < T(w) and w ≤ Tⁿ(−3).
3. At every binary min or max gate in every one-turn computation, the same weak order of its children holds when evaluating at a and at w. A tie at either endpoint admits either ordering.

4. For the [strategy guarantee](attainment.md), the implementation also checks separation. If one input at a gate is strictly larger at a, that same input at w must be at least the smaller input at a. This additional inequality holds sufficiently close to a by continuity.

All tests are finite. A node label is a rational number or a variable, a sum, a rational scaling, a minimum or a maximum. Dice probabilities use 36 equal contributions. The accepted offer has factor two and no second offer before rolling. The check covers all subexpressions, including choices that the first player's strategy will never use.

## Soundness

The third check proves by induction that for all 0 ≤ t ≤ 1,

    T((1−t)a+tw) = (1−t)a+tT(w).

Let x be the true least solution, which is at least Tⁿ(−3). If a exceeds x anywhere, set

    t = max_i (a_i − x_i)/(a_i − w_i).

Then 0 < t ≤ 1, and y = (1−t)a+tw lies below x with equality in at least one coordinate. But T(y) > y in every coordinate and T(y) ≤ T(x) = x. This is impossible in the coordinate with equality. Thus a ≤ x, and the fixed point check gives the reverse inequality. The argument also gives a local bound on convergence. For c the maximum of (a_i−T(w)_i)/(a_i−w_i), we have 0 ≤ c < 1. Each subsequent iterate is bounded below by a−cᵏ(a−w). The last quantitative refinement follows by monotonicity and the segment identity.

## Why a certificate exists

Let a denote the true least solution. For each integer m ≥ 0 iterate the modified map

    Cₘ(y) = max(−4, T(y) − 1/(m+1))

from the constant vector −4. The maximum is coordinatewise. It has a least fixed point wₘ in [−4,a], by increasing iteration and continuity. The sequence wₘ is increasing in m. Its limit v is a fixed point of max(−4,T(v)). Because T(−4) ≥ −4, monotonicity gives T(v) ≥ −4, hence T(v)=v. Leastness gives v=a.

Since a ≥ −3 and the dimension is finite, eventually every coordinate of wₘ is strictly above −4, and therefore wₘ < T(wₘ) ≤ a. Strict comparisons at a persist in some open neighborhood of a by continuity and finiteness of the one-turn circuits. Ties allow either order. Choose m large enough for this neighborhood. Preserve membership in it, and both strict coordinate inequalities, by a sufficiently close rational approximation w to wₘ. Finally Tⁿ(−3) tends to a, so some finite n covers w.

## Lean and executable scope

* [Strict](../DoubleSix/Strict.lean) proves existence of nearby rational witnesses for continuous monotone maps given a suitable lower barrier and least solution.
* [Segment](../DoubleSix/Segment.lean) proves the maximum-ratio argument.
* [Piecewise](../DoubleSix/Piecewise.lean) proves that rational gate tests certify the full segment and hold locally.
* [Circuit](../DoubleSix/Circuit.lean) builds the expressions from the legal checker traces and proves equality with the unlimited-cube operator.
* [Search](../DoubleSix/Search.lean) implements the checker and proves soundness, completeness and termination of a search through natural codes for table pairs and horizons.
* [Extremal](../DoubleSix/Extremal.lean) instantiates the algorithm on the actual backgammon domain and proves the results for both orientations. Use make proof for the whole development.

The witness table costs one additional rational per coordinate. The horizon test can be checked in n forward passes in a memoized implementation, with two rolling layers. The simple Lean verifier can recompute subtrees. Its search uses a list of all ordered positions, possibly with several representations of the same physical board, and exhaustive coding of tables. The symmetry reduction in the bounded solver is separate. No full-size run is claimed. Further work must determine the numerical outcome, not just the decidability, of the uniqueness test. Ordinary expected winnings are still undefined for some pairs of unrestricted strategies.
