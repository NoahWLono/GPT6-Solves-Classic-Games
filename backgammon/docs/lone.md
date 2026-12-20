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
