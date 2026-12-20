# Certifying every normalized solution with a strict comparison

A small local residual need not measure distance to a solution of the unlimited doubling equations. Even a pair of locally valid Bellman inequalities could miss another solution. Here is a two-vector certificate for **global enclosure**, with separate costs for finding and checking the second vector. It is applicable to the [personal-limit question](unlimited.md). It does not make the expected payoff exist for every unrestricted pair of strategies.

## Maximum violation

Use a named player's signs, so the operator F is monotone. Let x be any real fixed point. Give a proposed lower bound a and a strict outer vector w < a with w ≤ x. Write z(t) = (1−t)a + tw. It suffices to check

    zᵢ(t) < Fᵢ(z(t))    for 0 < t ≤ 1

at every coordinate where aᵢ > xᵢ is possible. If there were a violation, choose i maximizing (aᵢ−xᵢ)/(aᵢ−wᵢ). Its value t lies in (0,1]. Then z(t) ≤ x with equality at i. Monotonicity would give xᵢ < Fᵢ(z(t)) ≤ xᵢ.

This argument uses finiteness, monotonicity and an outer bound, without a contraction estimate. [Ray.compare](../DoubleSix/Ray.lean) proves it. The [checker step](../DoubleSix/RayRoll.lean) interpolates the *same* legal action at both ends of the segment for maximizing nodes. At minimizing nodes every alternative must pass. It includes terminal payments and the ordered roll average. [Ray.money](../DoubleSix/RayGame.lean) combines the tests with the offer, pass and take branches of the full normalized operator. One may set a = x and w = x−1 on the complement of a closed set of interest.

## Tests in roller coordinates

Write A for opponent-owned and B for roller-owned. The roller prices satisfy

    A = R(B),       B = max(R(A), min(1,2A)),

where R maximizes over checker choices separately for each roll, negating the next roller's price. These equations are shorthand for both named-player orientations. One cannot assume that a solution is symmetric. Use the lower price L when the named player rolls and minus the upper U when the other player rolls. Check both choices of the named player. Reflection here exchanges the inequalities, without imposing equality of reflected solutions.

Check the inner intervals by ordinary outward Bellman inequalities. Supply strictly wider endpoints P < L ≤ U < Q for each owned right.

* For the outer lower roll r⁻ use the endpoint minimizing the *inner successor upper* for that roll, evaluated at the outer successor upper. For the outer upper roll r⁺ use the best payoff over **all** endpoints evaluated at the outer successor lower. Both calculations negate the successor. Terminal payments are unchanged. These tests give affine comparisons along the whole segment even when the optimal checker play changes.
* Require P_A < r⁻_A and r⁺_A < Q_A. Require r⁺_B < Q_B. On the lower B branch select one action at the inner endpoint. Require P_B < r⁻_B if rolling, or P_B < min(1,2r⁻_A) if offering.
* For the upper B offer put a = 2U_A, d = 2r⁺_A, b = U_B, e = Q_B. The inner tests give min(1,a) ≤ b and e > b. For b ≥ 1 the pass option suffices. Otherwise if d ≤ 1 require d < e. If d > 1 require

      (1−b)(d−a) < (1−a)(e−b).

  This checks exactly the interior breakpoint where the interpolated take price reaches one. [Ray.cap](../DoubleSix/Ray.lean) gives min(1,(1−t)a+td) < (1−t)b+te for every 0 < t ≤ 1.

The inner A upper may exceed its inner upper roll, and the lower may be below its inner lower roll. Those slack bounds can replace the inner roll endpoints when comparing offers. With the owned prices enclosed, either centered right follows by bounded stopping up to the first offer or checker finish. Pay the offer branch its fixed continuation price, bounded using A, and apply the inner lower and upper inequalities. Uniform termination still holds after this extra stopping. Jacoby affects only centered terminal awards.

An outer vector must cover each fixed point. The basic range ±3 works. A tighter option uses an independently verified cubeless interval for E and the [ownership inequalities](obstruction.md) to bound A by [E−1/2,E] and B by [E,E+1/2]. Intersect these bounds with ±3, and optionally repeat outward Bellman updates intersected with prior bounds. Only this short preliminary sequence and the final strict comparison need checking. The search for P,Q can take many more passes.

## Reproduction and scope

Run `make check-corridor` or `make generate-corridor`. The [second implementation](../src/check_corridor.cpp) reconstructs legal endpoints with count vectors, independently of the [search](../src/corridor.cpp). Files in [certs/corridor](../certs/corridor/) decompress to four signed little-endian 64-bit integers per placement in the same order as the live cube grid. They give P_A, Q_A, P_B, Q_B in units of 2⁻²⁸. Each absolute integer is below 2⁴⁵. The inner grid has eight signed 32-bit entries at that scale. Optional cubeless inputs have two signed 64-bit entries at 2⁻⁵⁶. Weighted sums fit signed 64 bits. Breakpoint products use signed 128 bits. The first three rows encode terminal payments. Illegal pairs are padding.

| Population | Live boards | Starting bound | Preliminary sweeps | Search passes | Maximum width × 2²⁸ | Interior breakpoint tests |
|---|---:|---|---:|---:|---:|---:|
| One original | 601 | ±3 | 0 | 56 | 124 | 258 |
| Last one | 601 | ±3 | 0 | 55 | 88 | 344 |
| Two original | 106,552 | cubeless | 2 | 225 | 122 | 10,394 |
| Last two | 106,552 | cubeless | 0 | 342 | 126 | 12,243 |

[Generation](../benchmarks/corridor-build.txt) took 22.7 seconds for the four cases including replay and negative tests. [Independent replay](../benchmarks/corridor-check.txt) took 3.2 seconds including decompression and rejection of corrupt terminals, direction and range errors. The [search trials](../benchmarks/corridor-pilot.txt) and [limit tests](../benchmarks/corridor-limit.txt) illustrate a failure mode. On two original checkers one preliminary sweep still led the search to its magnitude limit after 371 passes. This does not establish impossibility of a better certificate.

The Lean result verifies the mathematical implication from the comparisons. The concrete rows are checked by native code, without a Lean refinement of the file reader or arithmetic implementation. The enclosure alone neither proves uniqueness nor certifies a safe strategy. The [separate policy and stake proofs](safe-money.md) give those stronger conclusions in the listed domains.
