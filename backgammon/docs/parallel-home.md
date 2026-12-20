# Kernel verification by packing opposing home boards into integers

These certificates describe standard fifteen-checker positions. Every checker is home or off and each player still has between one and the indicated number of active checkers. They cover decisive win probabilities, the centered two-away versus one-away post-Crawford match, and the value of each legal roll and move even after an omitted double. See the [scalar proof and formulas](late-match.md#kernel-verification-for-all-three-left-home-positions). The same [optimality equivalence](../DoubleSix/HomeMoves.lean) applies here.

| Active at most | Live sides | Live ordered pairs | Ordered decisions per phase | Evidence |
|---|---:|---:|---:|---|
| 4 | 209 | 43,681 | 1,572,516 | [Lean](../DoubleSix/Parallel4Final.lean), [win6 and trace check](../benchmarks/parallel4.txt) |

~~~sh
LEAN_NUM_THREADS=1 make check-parallel N=4
PYTHONPATH=src python3 scripts/parallel_home.py 4 3,3,3,3 1,1,1,4 --dice 1 1
~~~

The first command regenerates every data and proof module, compares it with the supplied source, checks each decisive price against the separately stored six-checker database and builds the theorem in Lean. The second [reads the packed data](../scripts/parallel_home.py) and prints optimal endpoints with one legal trace per endpoint. Coordinates count down to zero. The reader checks the endpoint set using the full 15-checker [rules](../src/rules.py). The [generator](../scripts/sheet.py) and reader are external programs. Neither is part of the proof. Price verification uses `decide +kernel`, with no native evaluation oracle.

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

The leader-at-center price is derived by clipping each input to at least \(q\) before taking the maximum. The formal book uses half-scale \(36q\). This removes all divisions in the derived field. The trailer's post-roll values then follow directly from the leader field and the terminal tie price. [ParallelHome](../DoubleSix/ParallelHome.lean), [ParallelSum](../DoubleSix/ParallelSum.lean), [ParallelReplay](../DoubleSix/ParallelReplay.lean) and [HomeSeal](../DoubleSix/HomeSeal.lean) transfer these checks to the full signed match equations. Ten ordered proof blocks cover 210 indices including the terminal index at size four. The [integrated build](../benchmarks/lean.txt) checks the final statement and dependencies. This arithmetic needs arbitrary-size integers. It reduces repeated work in the proof but does not make storage subquadratic.
