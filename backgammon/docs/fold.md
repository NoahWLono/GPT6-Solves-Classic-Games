# Lossless compression by cutting the contact cycles

The two consecutive [wide grids](factor.md) can be recovered from **one byte per board** plus **one eight-byte price for each of two exceptional sets**. The decoder uses the exact last update and does not run value iteration. The application to a certificate needs both the digest comparison and the independent Bellman verifier.

## Which data to keep

Write \(V\) for the penultimate integer column and \(W\) for the final one in roller coordinates, including the positive bias \(c\). On both sides use a sorted list of distances from 0 to 25. For each live board \((x,y)\), with \(x\) on roll, store the absolute difference \(|W-V|\). Reject gaps above 255 or the wrong sign. Store \(V(x,y)\) as well if

1. \(x\) has a checker on the bar, or
2. both bars are empty and the **reverse** orientation \((y,x)\) has some roll with no legal checker movement.

The second test asks whether any die has no legal first step. A double of that die is then a pass. Conversely a forced empty turn allows no first step on either die. For each source list, make six bitsets of possible destinations ignoring blocks. Include off as bit zero. A die fails if the opponent's points with at least two checkers cover its entire bitset.

## Recovery proof

Let \(M_d(x,y)\) be the smallest previous price of a legal successor after ordered roll \(d\), signed in the successor's coordinates. Use the terminal prices of the game at bear-off. With \(S=\sum_d M_d\) the last update is
\[
 W(x,y)=\left\lfloor\frac{72c-S+r}{36}\right\rfloor,\qquad
 r=\begin{cases}35&\text{odd final iteration},\\0&\text{even}.\end{cases}
\]
On odd iterations subtract the stored width from \(W\) to get \(V\), and on even ones add it. This is an integer identity from the verified last-update condition, independent of the convergence rate.

Consider first rows with the roller off the bar and the other player on it. Every live successor still has a checker of the next roller on the bar, so its \(V\) is known. Now take all positions with neither on the bar by increasing **total pip count**.

* Any hit makes the successor a bar row.
* Any nonempty turn without a hit strictly decreases the total.
* A forced empty turn reaches the reverse orientation whose value was stored.

Thus the recurrence never requires an unknown \(V\), even on a forced pass followed by a second forced pass. A reverse-pass seed is also recomputed and compared. For bar rows whose values were saved, the width and the old price give the final price directly.

## No full turn graph

The [decoder](../src/factor_fold.cpp) keeps the best prices by die after one step and by unordered pair after two. For a mixed roll first use a two-step price if available, then the higher playable die, then the lower, then the zero-step price. For a double with some legal two-step prefix, look up the remaining two-step price for each such prefix. Its two high priority bits rank the number of moves used before comparing prices.

For opponents on the bar keep all two-step results for movers off the bar. Process opponents by decreasing bar count, movers by increasing rank. Every hit increases that bar count, and every move without a hit decreases the mover rank. With both bars empty, if neither of the first two steps of double \(d\) hits, they decrease the mover's pip count by between 1 and \(2d\). A circular buffer per opponent and die can reuse a slot once \(2d+1\) distinct pip layers have passed. Give it the maximum total size of \(2d+1\) consecutive layers, assigning slots by pip order modulo this capacity. Opponents can be processed in parallel with a barrier between total pip counts. For four slots the six capacities are 1,547, 2,575, 3,587, 4,591, 5,571 and 6,537. A hit uses the permanently retained bar cache.

## Binary layout and checking

DFL1 has eight little-endian 64-bit unsigned words, the same as the last DSF2 grid with magic changed to 0x314c4644. They encode magic, checker slots, singles flag, final iteration, units per point, bias, number of possible sides, and live pair count. For each positive roller ID in increasing colex order write all live widths as bytes in opponent order, then the exceptional old prices in that same order as 64-bit words. No window size, floating point value, policy or neural model is used as a decoding hint.

The input file has no self-authenticating checksum. A damaged seed can decode to a plausible different table. Always compare the emitted digests to the registered SHA-256 entries and run the separate policy checker. The [test suite](../benchmarks/fold-test.txt) exercises both iteration parities and both scoring rules, checks exact bytes with multiple thread counts, and injects header, length and price damage.

## Last four of fifteen

The [archive](../certs/fws4-fold) uses 12 parts. From 339,136,154 live boards, store 52,674,128 bar prices and 1,508,982 additional reversed-pass prices. That is 54,183,110 old endpoints. The width stream includes all boards. The uncompressed representation occupies 772,601,098 bytes. [Zstandard compression](../benchmarks/fold-late4.txt) reduced it to **525,646,026 bytes**, including both grids originally occupying 5,426,178,592 bytes. The [full check](../benchmarks/check-fold-late4.txt) reconstructed 286,462,026 rows, including a consistency check on reversed passes, and matched both SHA-256 digests. Wall time 172.659 seconds, peak RSS 11,465,708 KiB. The point proof and digests are separate small files.

Use Linux x86-64, a C++20 compiler with OpenMP, OpenSSL headers and Zstandard. Allow 16 GiB RAM. The check-only mode needs little temporary disk. Writing both grids needs about 5.5 GB extra. The decoder has no explicit AVX-512 requirement.

```sh
export OMP_NUM_THREADS=4 OMP_WAIT_POLICY=PASSIVE
make build/factor_fold
python3 scripts/fold_files.py check fws4  # decode, hash, discard
make unpack-late4     # write both, also run independent action and embedding checks
# From the two DSF2 grids, reproduce the archived stream
set -eo pipefail
b=build/fws4full
build/factor_fold pack "$b.prev" <"$b.last" | zstd -T1 -7c >"$b.fold.zst"
python3 scripts/fold_files.py split fws4
```

The compression bitstream can depend on the Zstandard version. The two reconstructed grid digests are independent of it. A fresh solve from the original rules and trivial bounds remains available via `make reproduce-late4`.

## Four original checkers

The [ordinary award archive](../certs/fw4-fold) uses the same 54,183,110 seed positions. Their prices change because gammons and backgammons count. [Compression](../benchmarks/fold4.txt) gave **527,872,636 bytes**. [Recovery](../benchmarks/check-fold4.txt) took 176.859 seconds and 11,465,472 KiB peak and matched both original digests. In both cases the recovery step examined 85,297,169,802 two-step prefixes. It can skip the seeds where the roller is on the bar. The complete independent Bellman checks include that additional work.

```sh
export OMP_NUM_THREADS=4 OMP_WAIT_POLICY=PASSIVE
make check-fold4     # recover both variants and check the four hashes in sequence
make unpack-factor4  # write ordinary grids and run policy and opening tests
make test-fold       # small round-trip and rejection tests
```

To regenerate the split files, replace `fws4` with `fw4` in the compression commands. Each archive has a manifest of chunks and a separate checksum of the complete compressed stream. [Reader](../scripts/fold_files.py). The algebra governing recovery and the calibrated memory estimates refer to these particular four-checker archives. Other sizes, rules or iteration counts can change the number of anchors, or violate the one-byte width limit.

## Kernel-checked recovery

The formal proof works for arbitrary equal checker counts and arbitrary natural-number price functions, including unsorted lists of checker distances. For a table indexed by canonical positions, lift the table by sorting each list before every lookup. Prices include the bias. Terminal values belong to the supplied data, so a decoder can calculate them directly from the award rule.

* [FoldCut](../DoubleSix/FoldCut.lean) proves that every dependency of an unsaved position in the full legal turn relation is saved or has strictly smaller total pips. This includes hit sequences, passes and any order of the dice.
* [FoldWindow](../DoubleSix/FoldWindow.lean) proves the equivalence of six first-step tests to the existence of a pass, the \(2d\) bound on two-step pip consumption, and injectivity of circular indexing in a window of at most the allocated capacity.
* [FoldRestore](../DoubleSix/FoldRestore.lean) defines a reference decoder by bounded recursion on the pip count. It uses [Factor.optimal](../DoubleSix/Factor.lean) for the complete legal move set. The roll price depends only on the prices of legal full-turn successors, including when a different tied path is selected. Theorems `recover_from` and `injective` prove recovery and uniqueness under the stated order between the old and recomputed endpoint. The order is needed only on unsaved, valid boards.
* [FoldBias](../DoubleSix/FoldBias.lean) proves the displayed subtractive update when prices lie in \([0,2c]\). Theorem `byte_correct` gives actual `UInt8` width recovery when the gap is at most 255 on the unsaved, valid boards.

This establishes losslessness at the level of price functions. The proof does not check the compiled scanner, parallel scheduling, byte layout, the width hypothesis on the archived rows, or equality of a digest with some ideal data. Those remain separate native checks.
