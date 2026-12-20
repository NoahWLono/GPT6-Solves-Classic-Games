# Neutral quadratic payments in a contact game

Play an ordinary capped cube game on all 24 points with one active checker per player. The fresh opening puts both checkers at distance 24, with the actual 30 ordered non-tied opening rolls. The **original** variant has no men off and terminal multipliers 2 or 3. In the **last** variant each player already has fourteen checkers off and every played-out win is a single. In both cases a drop wins the current cube, without Jacoby.

Let \(J>0\) be the number of points awarded. Pay player zero
\[
  Z+u(J^2-\sigma J),\qquad Z=+J\text{ on a win},\quad Z=-J\text{ on a loss}.
\]
The added term has the **same sign convention on both outcomes**. The table reports the unique coefficient \(\sigma\) for which the fresh price stays exactly zero over the interval \(|u|\le 2^{-b}\). The values below are rounded for display. [Compressed certificates](../certs/heat) store exact rational numbers. Each radius is sufficient and may be conservative. The constructions illustrate the [full-game theorem](heat.md), with a different initial position. These coefficients apply only to the named one-checker games.

| Maximum cube | Original \(\sigma\) | \(b\) | Last \(\sigma\) | \(b\) | Pre-roll states per variant |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.123491803552 | 4 | 1.000000000000 | 0 | 1,202 |
| 2 | 3.791708552218 | 11 | 1.938853410738 | 9 | 3,606 |
| 4 | 4.193104050911 | 17 | 2.160773200025 | 15 | 6,010 |
| 8 | 4.886674443283 | 19 | 2.188509240305 | 16 | 8,414 |
| 16 | 4.895173416628 | 20 | 2.207579041787 | 17 | 10,818 |
| 32 | 5.055730913640 | 21 | 2.179880419978 | 18 | 13,222 |
| 64 | 5.074912143223 | 22 | 2.213106175013 | 19 | 15,626 |

There is **no general monotonicity in the cap** even for the last-checker game. The exact verified ratios at 16, 32 and 64 go down, then up. Taking a larger cube limit changes the optimal actions.

## What a tie can hide

Take the original game with cap 2. A roller at distance 6 against distance 1 can win two points on 27 rolls and loses two on the other nine. The unperturbed roll price is 1. A double is passed for 1. For player zero rolling, the two prices along the certified line are

\[
 \mathrm{roll}=1+u(4-2\sigma),\qquad
 \mathrm{double}=1+u(1-\sigma).
\]

Since \(\sigma>3\), positive \(u\) breaks the tie towards the double, negative \(u\) towards the roll. At cap 64 the perturbation separates 38 tied offer decisions in the original game, and 66 tied **responses** in the last game. This count includes all cube levels, both roller identities, and positions regardless of their frequency. Choosing arbitrary money-optimal actions and computing moments could miss these comparisons.

## The certificate

Index a pre-roll state by the roller and opponent distances from 1 through 25 (25 is the bar), the roller identity, remaining legal doublings \(i\), and ownership relative to the roller. Exclude overlap at distances summing to 25. For cap \(2^k\) there are \(2(1+2k)\) contexts and 601 boards each. The opening must roll and does not include a doubling decision.

1. The [proposer](../src/lone_heat.py) solves the primary money equations, retaining tied actions. For an estimated coefficient it improves the secondary policy and solves two systems for the first and second moments. Each pair of opposite turns needs just 50 unknowns, from landings on the bar. Update the candidate to \(E[J^2]/E[J]\) under that pair. This is a search procedure with no assumed convergence. Its result is accepted only by replay.
2. The [standalone replay](../src/check_lone_heat.py) uses the independent [ordered-dice generator](../src/check_mini.py). It reads only the 25 bar vectors per context. For each stake in descending order it reconstructs the rest by increasing sum of distances. Every live successor without a hit has smaller sum, and every hit returns to a supplied bar row. A take continues at a larger stake with the same roller and opponent ownership, so no new offer is possible before that roll. The verifier demands exact equality on all bar returns.
3. In the roller's units store the triple \((A,B,C)\) representing \(A+u(C-\sigma B)\). Here \(A\) is signed ordinary equity to the roller, \(B,C\) are the ordinary first and second moments with a positive sign when player zero rolls and a negative sign otherwise. Negate all three when the turn passes. Terminal multipliers and stakes are applied before comparison. At every max or min, compare the intercepts, breaking ties by slopes. Where the signs oppose, insist \(2^{-b}|\Delta C-\sigma\Delta B|\le|\Delta A|\). Thus exactly the same branch is optimal on the **whole** closed positive segment. Swapping named players and negating their prices gives the negative segment.
4. Every displayed value and every deviation therefore satisfies the full Bellman equations over that segment. Termination and uniqueness follow from the bounded-stake argument. With a single checker even repeated double sixes cannot postpone termination indefinitely. At a fresh opening, average the 30 optimal plays, applying the signs of the opening player. Require zero intercept, \(E[J]>0\), and \(E[J^2]=\sigma E[J]\) exactly. For any fixed \(u>0\), increasing \(\sigma\) by \(\Delta>0\) decreases every terminal prize by at least \(u\Delta\). This proves root uniqueness.

Files are xz-compressed JSON. Each fraction column begins with a hexadecimal common denominator followed by signed hexadecimal numerators. The summary holds \(\sigma,E[J],E[J^2]\). Each cut record gives \(i\), relative owner (−1 opponent, 0 center, 1 roller), roller identity, and the columns for opponent distances 1 through 25. Values are normalized by stake, and second moments by its square. The money column is shared between both identities. The verifier rescales to a common integer denominator times \(36^{50}\) for the acyclic part. It checks every division by 36 for a zero remainder.

## Replay and query

```sh
make verify-heat
make reproduce-heat
python3 src/lone_heat_query.py --cap 2 --board 6 1 --u 1/2048 --dice 3 1
python3 src/lone_heat_query.py --cap 2 --board 6 1 --u=-1/2048
python3 src/lone_heat_query.py --cap 64 --last --board 25 16 --stake 4 --owner roller --actor 1 --exact
```

The query reconstructs and checks the selected game first. It reports the roll decision, response if offered, and optional checker endpoints in current roller coordinates. The actor identifies player zero or one. A zero scale uses the positive-side rule on ties.

The [generation](../benchmarks/lone-heat.txt) took 80.36 CPU seconds, peak 105,492 KiB. [Independent replay](../benchmarks/check-lone-heat.txt) took 13.37 CPU seconds, peak 78,888 KiB. It covered 4,900 cut rows, 117,796 pre-roll states, and 4,241,076 ordered rolls including opening rolls. [Counts by case](../certs/heat/summary.json) and [corruption and regression tests](../tests/test_lone_heat.py) are available. The numerical replay uses Python integer arithmetic outside the Lean kernel.

## Kernel proof for the original game without a cube

The cubeless case admits a larger common interval and an independent proof of its exact maximal size. Give the winner's opponent the appropriate signed loss. Low outcomes are worth two, high outcomes three, and the added payment to player zero is the same for either winner. Use the policy and three integer charts in [the four-award solution](lone.md#four-different-payouts).

Let \(p\) be the probability of the high outcome with both sides using this rule in the fresh 24 against 24 opening. Average the high-award chart after the prescribed move over the 30 non-tied ordered tosses. Opposite opening orders give the same endpoint and opposite signs on ordinary equity. Thus the entire effect of \(u\) in the fresh game, as long as the rule remains optimal, is
\[
  u\big(4+5p-\sigma(2+p)\big).
\]
The unique neutral coefficient within this range is \(\sigma=(4+5p)/(2+p)\).

In the two facet inequalities for global optimality, the low and high signed prize components are exactly 2 and 3. The common shift is \(u(4-2\sigma)\), and the extra high payment is \(u(5-\sigma)\). Write \(o_{z,y}\) and \(v_{z,y}\) for the absolute ordinary and unsigned high-probability differences between the two alternatives at each boundary. Hence optimality on **all** rows requires and suffices that \(|u(5-\sigma)|v_{z,y}\le o_{z,y}\) for both boundaries. The tighter boundary is \((6,13)\). The maximal common radius for this policy is exactly
\[
  \delta=\frac{o_{6,13}}{v_{6,13}(5-\sigma)}.
\]

| Quantity | Decimal approximation |
|---|---:|
| High-award probability \(p\) | 0.0858622990917308956 |
| Neutral coefficient \(\sigma\) | 2.1234918035516325678 |
| Sharp common radius \(\delta\) | 0.1115240189172090232 |

Beyond that radius the prescription loses optimality somewhere. This argument does not locate a first change in the opening value alone. With no active cube here, a game with fourteen dummy checkers already off per side and the two custom terminal payments implements the original one-checker game.

[Opening calculation](../DoubleSix/LoneOpening.lean), [two facets](../DoubleSix/LoneQuadratic.lean), [neutrality](../DoubleSix/LoneCoefficient.lean), [exact fractions](../DoubleSix/LoneDigits.lean) and [final kernel statement](../DoubleSix/LoneResult.lean). The [numerical extractor](../scripts/lone_constant.py) computes proposed fractions and compares them to the independent first and second moments at cap one. The proof checks their integer cross products against the Lean tables. No decimal approximation enters the proof. The other cube caps above use the separate rational replay.

```sh
make check-lone-coefficient
LEAN_NUM_THREADS=1 lake build DoubleSix.LoneResult
```
