# Which sides can immediately follow a hit?

A fact about legal single steps removes part of the largest working array in the [alternating cube solver](rights.md).

Fix a player. Record the distances from home of all that player's checkers, using zero for off and 25 for bar. Include repeated distances. The side can be the **moving side** immediately after a legal hitting step, for some static opponent, exactly when

* some point q from 1 to 24 holds exactly one of its checkers, and
* if the player still has a checker on the bar, \(q\ge19\).

This is an image test for individual steps before filtering whole rolls for dice usage. It is a necessary condition for actual hits in full plays. It gives no test for reachability from an opening.

**Proof.** A hit lands on the opponent's blot. Before that step no checker of the mover could have been there. If a bar checker remains, the mover came from the bar and advanced at most six. Conversely take the selected singleton q back to 25 if \(q\ge19\), otherwise to \(q+1\). In the latter case the bar was empty. Put one opposing checker at \(25-q\), with the rest off. The indicated die and source are legal, and the hit recovers the given side up to permutation. [Lean equivalence](../DoubleSix/HitTarget.lean) · [kernel check](../benchmarks/hit-lean.txt).

## Cache and enumeration

Every change of opponent list inside a checker turn is a hit. Keep the whole local tile for same-list reads. For reads after a hit, the old algorithm kept a block if at least one lane was disjoint. Now also require the side to be an image under the hit test. The code tests this by traversing one-step edges and marking children when the landing was previously empty for the mover. Terminal sentinels are retained separately.

| Active limit | Live pairs | Possible mover lists after a hit | Excluded nonempty lists | Live hitting steps |
|---:|---:|---:|---:|---:|
| 1 | 601 | 24 | 1 | 129 |
| 2 | 106,552 | 306 | 44 | 71,754 |
| 3 | 7,953,353 | 3,011 | 264 | 10,088,775 |
| 4 | 339,136,154 | 21,736 | 2,014 | 641,812,092 |

The [address audit](../src/check_hit_cache.cpp) checks equivalence to the singleton test on every side and verifies the lookup on every live hitting step. Count once per board, distinct source and die. The count has an independent cross-check. If the mover occupies r distinct points and can advance to a previously empty board point, force a single opposing blot there. The remaining \(n-1\) opposing checkers can use off, bar and \(23-r\) board points. Thus this move contributes \(\binom{n+23-r}{n-1}\) hits. The address check shares the solver's enumeration and makes no price comparisons. [Audit log](../benchmarks/check-hit-cache.txt).

On four checkers, the full-block cache of 8,117,682 vectors of 19 fields each becomes [7,409,535 blocks](../benchmarks/hit-plan.txt) including the sentinel. At 1,216 bytes apiece this saves **861,106,752 bytes**. Estimated principal arrays for the two owned rights drop from 15,557,535,812 to 14,696,429,060 bytes with four threads. This leaves more room to check proofs while computing.

```sh
LEAN_NUM_THREADS=1 lake build DoubleSix.HitTarget
OMP_NUM_THREADS=4 make test-hit-cache
```

The [cross-check](../benchmarks/hit-test.txt) compares consecutive raw grids to the earlier full-block layout, using one thread in the original and two in the filtered version. It tests original scoring and last-checker scoring through three active checkers. The four-checker check covers all hit addresses without allocating the two price arrays. This validates the memory reduction at the step level. A price certificate still needs the [separate move and Bellman replay](rights.md).
