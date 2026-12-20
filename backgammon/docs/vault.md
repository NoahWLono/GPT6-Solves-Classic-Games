# Exact money-cube races in two passes

This implementation covers separated six-point home boards. One accepted double per checker turn is possible. The [finite horizon](separated.md) therefore makes the game integrable under every pair of strategies, even with no cube cap. No approximation of cube efficiency is made. The result is normalized by the current stake and independent of its absolute size.

## Solving two rights at a time

Let X be 2 plus signed equity to the roller. Use rights A when the opponent owns, B when the roller owns, C for ordinary center and J for Jacoby center. Write \(R_f\) for 4 minus the average of the best (smallest) opposing child price in field f, over all ordered dice. On finishing, charge the opponent a price 1 for a single or 0 for a gammon. At J all such exits pay a single. A backgammon is impossible in these home positions.

\[
 A=R_B,\quad D=\max(0,\min(3,2A-2)),\qquad
 B=\max(R_A,D),\quad C=\max(R_C,D),\quad J=\max(R_J,D).
\]

The pass result has price 3. At the accepted stake a doubled loss can be worse than minus two, so the raw offer price can be negative. Clipping it from below at 0 preserves the max because rolling has price at least 0. For an actual reply compare the **unclipped** take result with passing. A player can always roll and cannot be forced below the ordinary loss range by the offer. Backward induction bounds all four pre-roll prices by [0,4].

The owned fields close under legal checker moves. Ownership persists once a take occurs, so Jacoby cannot change these fields. This permits solving A and B first. After that, the centered passes need information about A only at their current pair. A full double journal containing every rational A would still be large. Instead, record one of three kinds of information.

* A pass price when the offer is capped at 3.
* The exact D, in the same units as the two centered prices.
* An upper bound q on D, rounded upward to a multiple of 1/64. Require **both** raw centered roll prices to be at least q, or reject. This decision can only omit an offer that does no better than rolling. The same argument covers D=0.

The [filter file](../certs/filter15.bin) is a hint to use the literal case for particularly close comparisons. The proof of any omitted offer uses the exact owned and centered recomputations. In particular a bad filter can cause failure but cannot turn a losing roll choice into a certified optimum. The candidate mask is formed from earlier [coarse intervals](homecube.md). With U for the earlier upper endpoint of A in signed units, Z the lesser upper endpoint of the two centers, and S=16,383, a pass is predicted when \(2(U-40)\ge S\). Otherwise omit if \(2U+256\le Z-40\). All other pairs request exact prices. The extra 256 grid units cover upward rounding to 1/64. A strict roll advantage or an exact upper bound suffices in the verifying pass, whatever the mask proposes.

[OpenRace.lean](../DoubleSix/OpenRace.lean) proves agreement of **all** real normalized fixed points at each separated position and correctness of an executable finite-depth rational solver with checker and cube decisions. It does this for arbitrary separated distances, beyond the six-point scope of the C++ files. The key step lifts n turns into a personal-limit game where the limit cannot yet matter and the survival term is zero. [PriceBook.lean](../DoubleSix/PriceBook.lean) proves agreement of the owned fields, the shifted offer equation before lower clipping and the omission test. The owned-iterate and corresponding-limit equalities also hold with contact. None of this establishes uniqueness on the full contact game.

## Files and trust boundary

The two programs use a [triangular frontier](precise.md). M is the number of sides including empty. In pass one order each record as A,B and in pass two as C,J. Stage i emits pairs (i,j) for i≤j<M then (j,i) for i<j<M. Each 96-byte record contains two prices as 24 little-endian uint16 digits in radix 46,656, most significant first, representing \(36^{71} X\). A column corresponding to a side of longest remaining length h needs only \(\lfloor 2h/3\rfloor+1\) digits per field. Truncation is exact. Both arithmetic paths check discarded digits and exact division. The optional `dump` writes these records.

The price book is framed by stage. A little-endian uint32 gives the byte size of one Zstandard frame. Its decompressed contents begin with one tag per pair in the stage's order. Tags 0…192 mean verified upper bound tag/64. Tag 193 means exactly 3. Tag 194 requests a literal. After all tags follow the literals in order, each as a one-byte count of significant limbs followed by that many leading uint16s. All unrecorded trailing limbs equal zero. Each `.rows` file concatenates one SHA-256 digest per stage, covering the two-field record bytes and then the **decompressed** book stage. Variations in Zstandard compression cannot affect these commitments. The mask is a stream of little-endian length-prefixed Zstandard frames containing at most 1 MiB of uncompressed data each. Read the bits in stream order, least significant first. Without a mask, request every nonconstant price explicitly.

The [producer](../src/vault.cpp) uses nibble-based transitions, minimizes X, and computes \(4-\mathrm{mean}\) by splitting each total into quotient and remainder before borrowing. The [checker](../src/check_vault.cpp) uses the independent Python multiset graph, maximizes child loss \(4-X\), normalizes sums in radix \(36^6\) and uses long division. It regenerates an owned book in `.replay` and checks its exact bytes against the row commitments before using it to verify the two centers. It also counts responses and strict double decisions, treating roll ties as rolls. These are full independent arithmetic replays. They share the wire format, cache and graph ordering. Linux memory management, the compilers, standard library, OpenSSL hashes and native execution are in the computational trust boundary. There is no Lean replay of a multi-billion-record file.

[Temporary storage](../src/stripes.hpp) exploits the fact that a column needs a single entry at each step and a full suffix only when a parent of that side is rolled. At memory pressure choose the column with the latest next full use. Retain all entries up to that next use in memory and write the later suffix with zero tails and identical fields compressed. Check each restored suffix against its uncompressed SHA-256. A planned checkpoint uses the same lossless representation and requires a cut without active spills. A restart discards uncommitted suffixes. Give each run its own file prefix. Interrupted scratch directories use the suffix `.io` and contain no final results.

## Reproduction

Run in the backgammon directory on a little-endian Linux host with 4 KiB pages. Use the toolchain in the [README](../README.md). The optional large-file filter can be generated again from the earlier compressed tables.

```sh
make test-vault
make vault N=6 DUMP=dump
python3 scripts/compare_vault.py
make verify-vault N=6
make build/cash_mask
build/cash_mask build/c15.dsc build/center15.dsc certs/jacoby15.delta.dsc build/filter15.bin
```

For a small checkpoint exercise, save after side 96 and resume. The RAM budget below intentionally forces disk spills afterward.

```sh
build/vault 6 15 owned build/test6 cap=3 stop=96
build/vault 6 15 owned build/test6 cap=3 resume
build/vault 6 15 center build/test6 cap=3
cmp certs/vault6.owned.rows build/test6.owned.rows
cmp certs/vault6.center.rows build/test6.center.rows
```

All 3,407,716 prices of the [six-left run](../benchmarks/check-vault6.txt) matched the earlier exact singles table, with ordinary and Jacoby centers identical as required. [Automated negative tests](../scripts/vault_test.py) include three original checkers, where the two centers do differ, corruption, unsafe omissions and forced evictions.

## All standard six-point homes

The [owned replay](../benchmarks/audit15-owned.txt) independently checked 5,888,946,338 exact prices on 2,944,473,169 pairs, equivalent to 212,002,068,168 ordered roll cases. With the roller owning, 947,954,507 pairs strictly favor redoubling. At a hypothetical offer there are 1,088,727,777 strict passes, 25 indifferent replies and 1,855,745,367 strict takes. The two pre-roll rights agree exactly at 11,454,827 pairs. The [reconstructed journal](../benchmarks/audit15-journal.txt) matches the [original compressed digest](../benchmarks/vault15-journal.sha256).

The [center replay](../benchmarks/audit15-center.txt) independently checked the other 5,888,946,338 exact prices. Each of the 54,263 stages matched the [published commitments](../certs/vault15.center.rows). At 1,595,098,614 pairs the journal holds only an upper bound on the offer value. The verifier proved the offer no better than rolling for **both** centers in each such case. All other offers were compared exactly.

| Field | Strictly optimal offers | Rolling optimal, including ties |
|---|---:|---:|
| Roller owns | 947,954,507 | 1,996,518,662 |
| Ordinary center | 1,014,581,164 | 1,929,892,005 |
| Jacoby center | 1,014,705,444 | 1,929,767,725 |

The two centered prices agree at 2,874,543,201 pairs and differ at 69,929,968. The difference of 124,280 in total strict offers does not count all boards on which the decisions change. Across the four fields the replay covers 11,777,892,676 prices, equivalent to 424,004,136,336 ordered-roll price calculations. The two arithmetic passes used 4,451.680 s and 4,709.774 s wall time. The centered verifier peaked at 15,130,432 KiB RSS and 5,095,043,892 bytes of auxiliary storage in addition to the journal.

To rebuild or audit with 16 GiB RAM, allow at least 22 GB free in addition to the source and tools. Run production and replay separately. Keeping both journals requires an additional 6.59 GB. The 15,100 MB budget is the column cache alone. Leaving the optional dump disabled avoids over 565 GB of raw output.

```
export OMP_NUM_THREADS=4 OMP_WAIT_POLICY=PASSIVE
make vault N=15 VAULT_MEM=15100
make verify-vault N=15 VAULT_MEM=15100
```

## Query

```sh
make build/vault
python3 src/vault_query.py 6,6 6,6 --cube center --dice 1 2
python3 src/vault_query.py 6,6 6,6 --cube center --dice 1 2 --after-take
python3 src/vault_query.py 1 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1 --cube jacoby --dice 1 6
```

The [query](../src/vault_query.py) computes the union of both sides' descendant cones and stops after reaching the root. It validates each legal endpoint set and root Bellman equation against the reference rules. It returns exact values, possible ties, optimal replies and one legal trace per distinct optimal endpoint. Both sides use their own distances. For 6,6 against 6,6 the center decision is double/take. A sole checker on the 1 against fifteen checkers on 1 wins two points if played out before doubling under ordinary rules. At Jacoby center rolling scores one and an offered double is passed. A 1–6 roll must use the 6. A large query can approach the time and space requirements of the full sweep.

An [eight-original stress run](../benchmarks/vault8-stress.txt) exercised both nontrivial gammon scoring and secondary storage on 9,012,004 pairs. The centers differed on 905,615 pairs. It can be replayed from its two row files.

```sh
make build/check_vault
PYTHONPATH=src python3 -c "import verify; verify.export(8, 'build/sg8')"
cp certs/stress8.owned.rows certs/stress8.center.rows build/
build/check_vault 8 8 owned build/stress8 build/sg8 cap=40
build/check_vault 8 8 center build/stress8 build/sg8 cap=40
```
