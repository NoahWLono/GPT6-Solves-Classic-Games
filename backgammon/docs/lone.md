# One active checker per side on the full board

Both sides have exactly one checker in play at a distance from 1 to 25. A distance of 25 is the bar. Exclude pairs summing to 25 because they would overlap. This leaves \(25^2-24=601\) states before a roll, including contact. The two cubeless versions have different prizes.

* **One original checker.** Each win scores two points if the opponent is at 1 through 18 and three at 19 through 25.
* **Last of fifteen.** Fourteen checkers have already been borne off. Every win is a single.

## Checker rule

Follow the dice-use rules, including playing the higher die when required. If there is a genuine choice between hitting and playing past, use the mover's distance **after both dice**.

| Distance after the turn | Preferred play |
|---:|---|
| 0 | Either |
| 1 through 6 | Play past |
| 7 or more | Hit |

This is a rule for one active checker on each side. It makes no recommendation in contact positions with more checkers or with a live cube.

With one man there is never a made point. Each die order has a unique longest trace. [LoneWord](../DoubleSix/LoneWord.lean) proves this directly for the standard rules with any number of off checkers. [LoneTurn](../DoubleSix/LoneTurn.lean) proves completeness against the full legal-turn generator. [LoneOrder](../DoubleSix/LoneOrder.lean) proves legality of the proposed order. [LonePreferred](../DoubleSix/LonePreferred.lean) classifies all rivals.

Call the final mover distance \(z\), and the other checker's original distance \(y\). For an optional nonterminal hit, the competing successor states in the next roller's frame are \((25,z)\) and \((y,z)\). We necessarily have \(1\le z\le22,\ y\ge1,\ 19\le y+z\le24\). The last die after hitting would have size \(25-y-z\). If the mover instead bears off that turn, any hit was on a man already at distance 19 or greater. It cannot change the prize.

## Arithmetic and replay

For each scoring system, assess a candidate policy exactly. After a hit the new roller is on the bar. Every other live transition decreases the sum of distances. Eliminate in increasing order of this sum, retaining the 25 values with roller on the bar as formal unknowns. Solve the resulting 25 linear equations, improve the policy and check all legal alternatives. The [generator](../scripts/lone_fixture.py) starts from zero and reached verified values after three evaluations in both games. It cross-checks the earlier ordinary solution from a different move generator.

| Table | Common denominator bits | Sole endpoint | Strict hit | Strict avoidance | Two-endpoint tie |
|---|---:|---:|---:|---:|---:|
| [Original](../certs/one.json) | 487 | 20,416 | 720 | 360 | 140 |
| [Last](../certs/lone-last.json) | 488 | 20,416 | 720 | 360 | 140 |

The counts in the [generator log](../benchmarks/lone-generation.txt) are for ordered dice. The chart stores the roller's signed equity \(V\) as a natural number \(D(3+V)\) in a 512-bit slot. [LoneCore](../DoubleSix/LoneCore.lean) checks each proposed row for the prescribed rule by adding its code 36 times to the sum of successor codes in the opponent's perspective, using \(D(3-\text{prize})\) at a terminal move. The result must be \(216D\). Kernel reduction checks [all original rows](../DoubleSix/LoneFirst.lean) and [all last rows](../DoubleSix/LoneLast.lean). [Log](../benchmarks/lone-charts.txt).

[LoneRank](../DoubleSix/LoneRank.lean) separately checks strict preference for every nonterminal comparison in both tables. It also compares the two payoff margins by cross multiplication. The ratio of ordinary to singles improvement is smallest at \(z=6,y=13\) and largest at \(z=7,y=17\). Those two comparisons determine the constraints for an arbitrary linear combination of the two schedules.

```sh
PYTHONPATH=src python3 scripts/lone_fixture.py
LEAN_NUM_THREADS=1 lake build DoubleSix.LoneRank
```

## Sharp price theorem

Use the same payout when either player wins. Let \(P\) be the price with the losing man at distance 1 through 18, and \(Q\) the price at distance 19 through 25. Write \(V_s,V_o\) for the two tables in singles and original scoring. For **all real** \(P,Q\) the rule attains every post-roll optimum on the 601 boards if and only if

\[
  P L \le Q \le P H,\qquad
  0.7051264899904761 < L < 0.7051264899904762,\qquad
  1.7147501213777757 < H < 1.7147501213777758.
\]

The prices on both boundary rays are included. For a fixed comparison \((z,y)\), write \(s=|V_s(25,z)-V_s(y,z)|\) and \(o=|V_o(25,z)-V_o(y,z)|\). The exact numbers \(L,H\) are \((o-3s)/(o-2s)\) at \((7,17)\) and \((6,13)\) respectively. Throughout this closed cone, the equity in the roller's perspective is

\[
  V_{P,Q}=(3P-2Q)V_s+(Q-P)V_o.
\]

The two coefficients reproduce \(P,Q\) because the basis prizes are \((1,1)\) and \((2,3)\). Either coefficient may be negative. To show optimality, [LoneValues](../DoubleSix/LoneValues.lean) uses the ratio extremes above to prove the two facet inequalities imply every comparison. [LoneArena](../DoubleSix/LoneArena.lean) maps full legal plays including terminal payouts and player reversal to those comparisons. [LoneGame](../DoubleSix/LoneGame.lean) invokes uniqueness of the full stopping game after paying the actual value immediately off the domain. The domain is closed under **every** legal turn. Any stationary solution with the checked rows must equal the actual value there. The proof includes arbitrary returns to the bar.

For necessity, [LoneForced](../DoubleSix/LoneForced.lean) uses uniqueness in a second game with the prescribed play forced. If all its moves are optimal, the actual value must equal the same linear combination. [Two witnesses](../DoubleSix/LoneBoundary.lean) then force the constraints.

| Mover and opponent | Dice | Preferred order | Rival order | Boundary |
|---|---|---|---|---|
| 10, 17 | 2, 1 | 2 then 1, hit | 1 then 2, pass by | Lower |
| 13, 13 | 1, 6 | 6 then 1, pass by | 1 then 6, hit | Upper |

[Bounds](../DoubleSix/LoneBounds.lean) and [conversion to prices](../DoubleSix/LonePrices.lean) are checked over integers and reals. The result says the rule cannot be optimal everywhere outside the interval. It need not specify which state changes first at an arbitrary price farther outside.

## Strategy and scope

[Realize](../DoubleSix/Realize.lean) and [Advice](../DoubleSix/Advice.lean) give a general way to install a specified optimal legal trace when doubling is unavailable. [LoneLabels](../DoubleSix/LoneLabels.lean) extends the strategy to any ordering of checker lists with the same multiplicities. [LoneSolution](../DoubleSix/LoneSolution.lean) proves the interval theorem, values in both scoring systems, and security for the specified policy against limits of randomized, history-dependent deviations as in [History](../DoubleSix/History.lean). Outside the stated domain the construction uses abstract optimal selectors from the existence theorem. It requires no outside table for any play starting in the domain. The original-checker variant uses fourteen inert zeros in the arena and overrides the win schedule. Move generation has been proved for arbitrary padding, including zero.

[The Python query](../src/lone.py) returns exact rational prices. It rejects prize pairs outside the theorem. [Replay](../tests/test_lone.py) verifies both boundary rays on all 21,636 ordered decisions against the separate reference checker engine in [this run](../benchmarks/lone-extremes.txt). Python is outside the Lean trust boundary.

```sh
LEAN_NUM_THREADS=1 lake build DoubleSix.LoneSolution
PYTHONPATH=src python3 -m unittest discover -s tests -p test_lone.py
python3 src/lone.py                             # exact endpoints
python3 src/lone.py 13 13 --dice 1 6            # last of fifteen
python3 src/lone.py 10 17 --dice 2 1 --prizes 2 3
python3 src/lone.py 24 24 --prizes 1 5/3
```

## Four different payouts

The exact test extends to arbitrary real rewards to player zero. Write \(a,b,c,d\) respectively for a low win, high win, low loss and high loss, with “high” determined by the losing checker's distance, irrespective of the sign of a reward. Set

\[
 M=(a+c)/2,\quad P=(a-c)/2,\quad Q=(b-d)/2,\quad C=(b+d)/2-M.
\]

We computed a [third rational chart](../certs/lone-high.json) \(H(x,y)\). It gives the probability that either player wins the high award if **both use the rule**. In its renewal system the sign stays positive across every turn. The common scale has 455 bits. [Generation](../scripts/high_fixture.py) and [Lean kernel replay](../benchmarks/lone-high-replay.txt) are separate. With \(\sigma=+1\) for player zero on roll and \(-1\) otherwise, the prescription has fixed-policy value

\[
 M+\sigma((3P-2Q)V_s(x,y)+(Q-P)V_o(x,y)) + C H(x,y).
\]

**Necessary and sufficient for optimality everywhere**, check just two inequalities. For \((z,y)=(6,13),(7,17)\), use \(s,o\) as above, put \(v=|H(25,z)-H(y,z)|\), and require

\[
   (3P-2Q)s+(Q-P)o\ \ge\ |C|v.
\]

Indeed the premium risk is added for one turn orientation and subtracted for the other. [LoneHighRank](../DoubleSix/LoneHighRank.lean) verifies by integer cross products that each vector \((s_i,o_i)\) is a nonnegative combination of the two boundary vectors, and that the same combination of their \(v\)'s dominates \(v_i\). [LoneTilt](../DoubleSix/LoneTilt.lean) and [LoneBundle](../DoubleSix/LoneBundle.lean) prove the comparisons over the reals. The two witnesses worked in both orientations and thus force both inequalities. [LoneAdjust](../DoubleSix/LoneAdjust.lean) gives necessity, sufficiency and fixed-policy evaluation without assuming optimality. [LoneSchedule](../DoubleSix/LoneSchedule.lean) proves the result and security for any four rewards. For \(P=1\) the largest possible \(|C|\) is about 0.41922262, at \(Q\) about 1.15347719. These decimals help locate the intersection. The tests use exact arithmetic.

The signed high-event contribution in roller coordinates is \(D=V_o-2V_s\). The probabilities that the roller wins a high award and that the other player wins a high award are \((H+D)/2,(H-D)/2\). Subtract these from \((1+V_s)/2,(1-V_s)/2\) respectively to obtain the two low masses. [LoneDistribution](../DoubleSix/LoneDistribution.lean) proves the four masses nonnegative, summing to one, and pricing every fixed-policy schedule. Optimal play can be nonunique. The distribution is for this particular rule.

[Query and exact test](../src/lone_schedule.py) and [test log](../benchmarks/lone-schedule.txt) include the remaining two extreme rays, both turn orientations, outside perturbations and the joint distribution on every row. A score-dependent application requires the actual continuation prices and no future cube decisions. The criterion alone does not eliminate a live cube.

```sh
PYTHONPATH=src python3 scripts/high_fixture.py
LEAN_NUM_THREADS=1 lake build DoubleSix.LoneDistribution
PYTHONPATH=src python3 -m unittest discover -s tests -p 'test_lone*.py'
python3 src/lone_schedule.py 10 17 --pay 1 3/2 -1 -1 --dice 2 1
```
