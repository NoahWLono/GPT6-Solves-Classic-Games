# Computing both owned cube values in one alternating table

This extends the [matrix-free turn calculation](factor.md) to the two owned rights of the normalized money equations. A completed update, a local interval check, a proof of global enclosure and a proof of uniqueness are four different results. The commands below indicate exactly which checks are performed.

## Why one endpoint per right suffices

In roller signs write A for a cube owned by the other player, B for a cube owned by the roller, and R for the roll expectation with the next roller's price negated. A double followed by a take gives the original roller the dice with the other player owning. Set D(z) = min(1,2z). A simultaneous step uses

    A' = R(B)
    B' = max(R(A), D(A')).

Odd steps round each average up, even steps down. Use the **new rounded** A' for the offer. Even when rounding is present, the inequalities have the correct direction since D is nondecreasing. Start both fields at −3 in the original-checker game or at −1 when both sides have borne off at least once. The result after each even step is a lower bound in roller signs, and after each odd step an upper bound. The proof covers real normalized solutions with different values at the two permanent player orientations.

Here is the argument in permanent player 0's signs. Use a threshold k on both players' off counts. Define the initial bound M as 3 if k=0, otherwise 1. Every checker turn preserves the threshold. For any fixed point, the price U when player 0 owns is at most M. In fact wherever U>M the roll must be at least U, since offering cannot pay more than one if player 1 passes. The function equal to M on the threshold region, and U elsewhere, has roll value at most M on that region. Compare by stopping on the complement of the violation set, using bounded checker-only play. Exchanging players gives the other bound for the other owner. The ownership comparison fills in both remaining sides. [OwnedRange](../DoubleSix/OwnedRange.lean) proves these claims.

At step 0 the table holds lower bounds when player 0 rolls and upper bounds when player 1 rolls. Each roll depends only on continuations with the *opposite* roller. Dice, checker decisions and the two offer branches are monotone in permanent signs. Therefore one sweep flips the two directions. [Alternate](../DoubleSix/Alternate.lean) proves the comparison under every legal play, and also tracks finite iterates beginning at two different initial functions. [OwnedUpdate](../DoubleSix/OwnedUpdate.lean) proves that the two successive comparisons with the rounded take value suffice, and that two adjacent steps enclose every normalized fixed point after **any finite number** of successful preceding updates. No symmetry of a candidate fixed point, limiting argument or numerical tolerance enters this statement. The Lean result applies directly to the fifteen-checker model including the last-checker subgames. The same elementary proof works for a smaller original population.

## Implementation

The [producer](../src/factor_rights.cpp) has two compressed grids with the same block orientation. For each block compute A' in the space used by the transposed B. Then compute B' in the space used by the transposed A, reading A' directly for the offer. Swap grid names and invert the mapping of logical to physical block indices. On each field the complete partial-turn cache is rebuilt. No values from one right are reused as checker decisions for the other.

In the high precision pass each block of eight opposing lists in the bar cache has a 32-bit index. An all-illegal block points to a common zero sentinel. Each thread computes a full contiguous working tile and copies only blocks with a live lane to the persistent cache. The terminal mover row is always present. [Hit lookups](../src/factor_ops.hpp) translate a block index once per checker step, including the fallback of gathering distinct hit destinations. A legal step always produces a legal disjoint pair or a terminal, so the sentinel cannot supply a live payoff. A hit reaching another tile goes to an earlier schedule level. Inside one tile it goes to a strictly lower mover rank. No two tasks write the same bar block.

For the 339,136,154 live four-checker pairs, 1,620,229 of 9,737,910 eight-lane blocks are empty. With four threads the [planner](../benchmarks/factor-plan.txt) projects 8,857,532,692 bytes of principal allocations at 32 bits and 15,557,535,812 at 64 bits. These are working sets before ancillary arrays, allocator overhead and operating system memory. The lower precision uses the dense cache for speed.

Files begin with eight unsigned little-endian 64-bit words giving 0x31525344, population n, late flag, iteration, unit S, side count, live count and cubeless-only flag. A comes first, then B, each ordered by roller list then opposing list (the [colex order](factor.md)), skipping nonlive pairs. In plain mode there is only one field. S is 2²⁷ for original games or 2²⁸ for last checkers in the 32-bit pass, and 2⁵⁶ in the 64-bit pass. Each stored unsigned word is 1+S(M+v). Changing scale from S to T transforms a word z into 1+(z−1)T/S exactly. Doubling sends z to 2z−(1+SM), clipped above at 1+S(M+1) and below at 1. The lower clip has no effect on the maximum against rolling. The largest unsigned sum plus rounding offset is 36(1+6·2⁵⁶)+35 < 2⁶⁴.

The [second program](../src/check_rights.cpp) uses independently enumerated count vectors, both orders of each two-step prefix and a cached last two steps on doubles. In `step` mode it verifies the last transition exactly. For a full local check, omit `step`. It tests both inequalities including all cube responses, checks the precise final update and counts overlaps. The high-precision local check stores widths in bytes and rejects widths above 255. Use `flags=FILE` to collect unresolved decisions for further work. Each record is a pair of unsigned 32-bit words for the raw row index and a mask. Bits 0–20 mark checker overlaps in triangular dice order, 21 an offer and 22 a response. A reported overlap can be a tie. A local check alone does not certify the earlier steps or exclude a second fixed point.

## Reproduction and coverage

```sh
OMP_NUM_THREADS=4 make plan-rights
make test-rights
export OMP_NUM_THREADS=1
build/factor_rights 3 build/rs3 7 pair
build/check_rights 3 build/rs3 step
build/factor_rights 3 build/rsw3 3 pair wide from=build/rs3.last
build/check_rights 3 build/rsw3 step wide
```

The [two-checker suite](../benchmarks/test-rights.txt) checks the two scoring conventions, two precisions, both restart parities, explicit scale conversion, different thread counts and rejection of altered input. It includes local checks at steps 132 and 316. The [Hypergammon test](../benchmarks/rights3-step.txt) compares steps 7 and 10 at every live board, for both owners. This tests the representation on nontrivial contacts. The earlier [safe solutions](safe-money.md) remain the policy certificates for these games.

Use `every=K` to atomically replace the last checkpoint at multiples of K. The step count on resumption is **additional**. The flag `pair` saves the penultimate grid too. On four checkers a high-precision checkpoint takes 5.43 GB. Allow for an extra temporary copy if using atomic replacement. The native tests, including the new graph traversal and file arithmetic, sit outside the Lean trusted kernel.

## Exact comparisons inside a narrow table

Run `make test-right-proof`. This adds [inductive point and equality replay](../src/right_proof.cpp) to the preceding bounds and the [separate contraction and stake checks](drift.md). The [small tests](../benchmarks/right-proof-test.txt) give both scoring conventions through two checkers. The steps below illustrate a fully fresh scan of the final two fields. Their numbers are in units of current stake.

```sh
make build/factor_rights build/check_rights build/right_proof
export OMP_NUM_THREADS=2
build/factor_rights 2 build/sample 312 pair wide
build/check_rights 2 build/sample wide flags=build/sample.flags
build/right_proof 2 build/sample build/sample.flags make build/sample.points
build/right_proof 2 build/sample build/sample.flags verify build/sample.points
```

For verification use **new flags from the independent scan of the same grid**. The sparse checker only sees the listed decisions. A truncated list of entire records could omit a required comparison. The audit regenerating the flags is an essential part of the certificate. A known point list can replace the make step.

Write \(D=36^{12}\), \(S=2^{56}\). Check single-value clips first. If the roller has borne off, its lower price can be raised to −1. If the opponent has borne off, its upper can be lowered to 1. To see this by Bellman inequalities, an immediate loss on a voluntary roll is impossible, a terminal win against a player who has borne off pays just one, and the two off counts cannot decrease. Every roll thus preserves the clips under exchange of the sides. The pass option makes the offer worth at most one, and a roll is always available. Intersecting the original invariant box with these clips retains invariance, so the unique solution belongs to the intersection whenever it is nonempty. Equivalently, use the no-offer and pass strategy on the relevant side. In the alternating computation the stronger bounds can already be exact on some rows.

The point file is text with one nonnegative key and one decimal offset per line. A key is four times the raw row index plus 0 for A or 1 for B. An offset is in units of \(1/(SD)\) above the clipped lower endpoint. In file order the verifier recomputes the entire row, with earlier points substituted and the other rows still intervals. Both bounds after rolling and applying the cube must equal the given point exactly. Only then can that point be used for later rows. The procedure does not rely on any cyclic point inference. Signed 128-bit arithmetic suffices, since \(216 SD < 2^{126}\) bounds the largest magnitude in the roll and doubled-price calculations.

For an observed roll choose a successor minimizing the tuple of corrected upper, clipped upper and key. All unflagged comparisons remain valid after narrowing. For a flagged choice verify that the chosen upper is no larger than every rival lower. When that fails compare affine forms for the two values in units of \(1/(36SD)\). For a roll every selected endpoint must be individually justified by its bounds, and all nonsingleton children retain their own variable. A known optimal offer is the pass constant or twice the corresponding A variable when the take side is proved. The affine check requires identical coefficient maps and constants. It does not re-use pending equalities to justify choices. For flagged offers use the corrected A interval for the offer and exact interval summation for the voluntary roll. Flagged replies compare the corrected doubled A interval to one. The tests also corrupt an in-range point, repeat a key and damage flag records to check rejection.

The small replay uses native code. Combining it with a global enclosure and the weight conditions is necessary for an unrestricted normalized-equation certificate. It is not on its own a theorem about the expectation of arbitrary unlimited play.
