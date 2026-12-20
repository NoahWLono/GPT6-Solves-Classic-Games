# Kernel verification by packing opposing home boards into integers

These certificates describe standard fifteen-checker positions. Every checker is home or off and each player still has between one and the indicated number of active checkers. They cover decisive win probabilities, the centered two-away versus one-away post-Crawford match, and the value of each legal roll and move even after an omitted double. See the [scalar proof and formulas](late-match.md#kernel-verification-for-all-three-left-home-positions). The same [optimality equivalence](../DoubleSix/HomeMoves.lean) applies here.

| Active at most | Live sides | Live ordered pairs | Ordered decisions per phase | Evidence |
|---|---:|---:|---:|---|
| 4 | 209 | 43,681 | 1,572,516 | [Lean](../DoubleSix/Parallel4Final.lean), [win6 and trace check](../benchmarks/parallel4.txt) |
| 5 | 461 | 212,521 | 7,650,756 | [Lean](../DoubleSix/Parallel5Final.lean), [win6 and trace check](../benchmarks/parallel5.txt) |
| 6 | 923 | 851,929 | 30,669,444 | [Lean](../DoubleSix/Parallel6Final.lean), [win6 and trace check](../benchmarks/parallel6.txt) |

~~~sh
LEAN_NUM_THREADS=1 make check-parallel N=4
LEAN_NUM_THREADS=1 make check-parallel N=5
LEAN_NUM_THREADS=1 make check-parallel N=6
PYTHONPATH=src python3 scripts/parallel_home.py 4 3,3,3,3 1,1,1,4 --dice 1 1
~~~

Each make command regenerates every data and proof module, compares it with the supplied source, checks each decisive price against the separately stored six-checker database and builds the theorem in Lean. The Python command [reads the packed data](../scripts/parallel_home.py) and prints optimal endpoints with one legal trace per endpoint. Coordinates count down to zero. The reader checks the endpoint set using the full 15-checker [rules](../src/rules.py). The [generator](../scripts/sheet.py) and reader are external programs. Neither is part of the proof. Price verification uses `decide +kernel`, with no native evaluation oracle.

## Reuse one-die moves

[HomeSteps](../DoubleSix/HomeSteps.lean) checks every index and every single die by expanding the single-step relation. It proves that composing these lists gives the full move set both ways, preserving endpoints up to permutation and deletion of borne-off checkers. Include both orders for unequal dice. A completely borne-off side has an absorbing transition. The equivalence to ordinary quota rules on separated boards is proved earlier in [Padded](../DoubleSix/Padded.lean). This avoids rechecking every legal full sequence separately.

A second reduction avoids enumerating all \(6^n\) arrangements of \(n\) checkers. At every side of length less than \(n\), supply an index for the result of inserting one more checker at each distance 1 through 6. Verify that these insertions preserve the intended multiset and increase the length by one. Starting at the empty side gives every order of every admissible layout by induction. [HomeSpan](../DoubleSix/HomeSpan.lean) checks this coverage proof.

## Exact parallel maximum

Let \(g=2^b\) and \(B=2g\). Encode \(m\) numbers \(0\le x_i<g\) by \(\sum_{i<m}x_iB^i\). Let \(G\) and \(L\) be the encodings of the constant vectors \(g\) and \(g-1\). For encodings \(X,Y\) form

\[
 Z=X+G-Y,\qquad A=Z-(Z\mathbin{\&}L),\qquad
 M=A-\lfloor A/g\rfloor,\qquad H=Y+(Z\mathbin{\&}M).
\]

The digit of \(Z\) is in \([1,2g-1]\), so subtraction never borrows from the next position. At a digit with \(x_i\ge y_i\) the contribution to \(A\) is \(g\), otherwise zero. Consequently \(M\) has digit \(g-1\) or zero and \(H\) encodes the pointwise maximum. The difference is never added to a different digit. [Lanes](../DoubleSix/Lanes.lean), [LaneMax](../DoubleSix/LaneMax.lean) and [LaneCheck](../DoubleSix/LaneCheck.lean) prove the arithmetic including a test for high garbage bits, incorrect guard digits and prices out of range. Only natural-number arithmetic is used.

## Checking the entire game

Let \(q\) be the half-scale of the supplied decisive prices. Column \(k\) contains digits
\(2q(1-W(j,k))\) for all live \(j\), with \(k=0\) a terminal column of \(2q\). The columns are candidates. Check \(72q<g\) and check each column. For each mover \(i\), take a packed maximum of the appropriate columns for each of the 36 rolls, then add. Compare the result with 36 times the packing of the proposed probabilities \(2qW(i,j)\) obtained by reading across the columns. The size test rules out cross-digit carry, so this gives every decisive equation.

The leader-at-center price is derived by clipping each input to at least \(q\) before taking the maximum. The formal book uses half-scale \(36q\). This removes all divisions in the derived field. The trailer's post-roll values then follow directly from the leader field and the terminal tie price. [ParallelHome](../DoubleSix/ParallelHome.lean), [ParallelSum](../DoubleSix/ParallelSum.lean), [ParallelReplay](../DoubleSix/ParallelReplay.lean) and [HomeSeal](../DoubleSix/HomeSeal.lean) transfer these checks to the full signed match equations. Ten ordered proof blocks cover 210 indices including the terminal index at size four. Twenty-two cover 462 at size five. The [integrated build](../benchmarks/lean.txt) checks the final statement and dependencies. This arithmetic needs arbitrary-size integers. It reduces repeated work in the proof but does not make storage subquadratic.

## Five-checker example

The trailing player on roll has all five active checkers on the five point. The opponent has one each at distances 3, 5 and 6 and two at 1. Doubling is strictly best and the opponent takes. The winning chance is \(1164854318990399/4113178245070848\), compared with \(1046136485674043/4113178245070848\) if the trailer rolls. With a roll of 1-1 after a take there is only one optimal endpoint, at distances 3, 4, 4, 5 and 5. If the mover instead leads at center, all five legal endpoints on 1-1 earn one half. [Values and traces](../benchmarks/parallel5.txt).

~~~sh
PYTHONPATH=src python3 scripts/parallel_home.py 5 5,5,5,5,5 1,1,3,5,6 --dice 1 1
~~~

The [kernel build](../benchmarks/parallel5-lean.txt) took 2,318 CPU seconds with peak RSS 5,469,228 KiB. [Regeneration](../benchmarks/regenerate-parallel5.txt) of the size-four and size-five Lean inputs gave identical files. A [proved alternate packing recurrence](../DoubleSix/HomeSpeed.lean) is available for larger sizes. Its final digit uses the original index function directly. This avoids repeatedly evaluating a composition of shifted indices.

## Six-checker proof and example

At size six the [data module](../DoubleSix/Parallel6Data.lean) uses 110 bits per digit and half-scale 8,459,117,637,862,050,464,804,269,719,552. The [77 row blocks](../benchmarks/parallel6-blocks.txt) each cover 12 of the 924 indices including zero. The last monolithic audit was stopped under memory pressure after the rows had passed. [HomeDomains](../DoubleSix/HomeDomains.lean) splits the remaining column and insertion tests into 22 further blocks of 42. Each block joins seven six-index kernel checks. The [final verification](../benchmarks/parallel6-lean.txt) includes the combined coverage and the game theorem. This is the successful replay reusing the earlier rows. The two build runs used 7,162 and 170 CPU seconds respectively, including some work on the superseded check. In the split build the peak was 2,547,608 KiB. [Regeneration](../benchmarks/regenerate-parallel6.txt) compared all the source modules at sizes four, five and six.

~~~sh
PYTHONPATH=src python3 scripts/parallel_home.py 6 6,6,6,6,6,6 1,2,3,4,5,6 --dice 2 1
~~~

Here the trailer should double and the leader should take. The trailer's match-winning probability is \(1303162128287057501/10661358011223638016\). If the trailer omits the double it is \(1199417037898485725/10661358011223638016\). The unique best endpoint on 2-1 after acceptance has one checker at 4, one at 5 and four at 6. With the same layout but the roller leading and the cube still centered, both legal endpoints earn one half. [Values and full traces](../benchmarks/parallel6.txt).

This verifies standard last-six home positions in the stated phases. Six original checkers without earlier bear-offs have different scoring rules. The larger full-home calculations with gammons are reported [separately](precise.md).
