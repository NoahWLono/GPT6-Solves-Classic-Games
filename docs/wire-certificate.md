# Local wire-certificate replay

The C++ producer emits untrusted certificate data. A separately implemented
checker compiled from Lean regenerates each row's legal successors using
the formal Board module. It independently validates each terminal, every
win/loss rank obligation, draw closure, successor presence, key format
and uniqueness, material membership, and coverage. The Lean search engine
is not used as the producer.

- CHK1: ASCII magic plus a little-endian 32-bit piece limit (1–4), then
  little-endian pairs of 32-bit key and 32-bit tagged rank.
- CHK2: same header with five as the limit, then low and high 32-bit key
  words and the tagged rank. This mode is specifically for kings-only data.
- The key begins with sentinel 1, followed by seven bits for each occupied
  square in increasing order (five-bit index, two-bit cell code), then a
  side-to-move bit. A tagged rank is four times the rank plus 0 = draw,
  1 = win, 2 = loss. A terminal must have rank zero.
- The rules in these files are board-only. Earlier history may introduce a
  claim and change a decisive outcome; see the formal transfer theorems.

`replay_classifies` in RestrictedReplay proves that checked outcomes agree
with the ambient arena when the covered subdomain is successor-closed.
`lookup_for_board` in WireCoverage ties the coverage walk to arbitrary
boards satisfying the local piece-and-material conditions. These are Lean
kernel proofs. Acceptance of a large file by the compiled checker is a
runtime observation, not a kernel normalization of that whole file.

With CHK1, native replay of up to four pieces accepted 14,722,180 rows and
49,383,794 transitions in about 142 seconds before adding a second explicit
coverage traversal. The full counts include both players to move and
one-sided synthetic terminal boards. A separate runtime comparison of all
6,408,836 shared positions with the [Checkers Arena public dataset](https://github.com/Pixel4youcorp/checkers-endgame-tablebase)
matched every result and decisive distance. The comparison uses our own
reader, pinned upstream commit `fa49f547b6ab0a33c27cad08f36f152f2dd91843`;
compressed reference SHA-256 `458c08a05af233a55e275a0631dc565f4cd0612a7c74bb9ee93a1c43fc05efd6`.
The data is CC BY 4.0 and is not bundled or uploaded. That external dataset
is an audit comparator, never an axiom or a dependency of the proof.

Six damaged certificates are rejected: malformed header, unaligned
length, missing row, duplicate key, incorrect label, and incorrect
terminal rank. A seven-move third-occurrence regression is kernel-checked
from its legal trace; equivalently placed kings with empty history
cannot claim a draw for repetition.

## Five-piece dependency experiment

CHK2 independently replayed 14,122,240 all-king boards through five pieces
and 67,176,620 transitions. The maximum decisive rank was 68.
CHK3 is a local 64-bit-key certificate for one red man against four white kings.
It joins previously verified CHK1/CHK2 dependencies by key, rechecks the current
slice's complete move graph and population, and verifies local ranked witnesses.
The compiled mixed replay accepted 1,762,040 rows and 8,591,517 transitions,
including 586,879 edges into dependencies. Its board-only outcomes were 881,044
wins, 880,417 losses and 579 draws from the side to move. These are subsets,
not the complete five-piece game. Nothing about these experiments classifies
the rest of the game or deploys these files.

CHK5 generalizes the same stitch to exactly one red man and four kings, with
a header word giving the number of red kings (1–3). CHK3 remains the original
zero-red-king wire format. The checker rejects out-of-slice records and
independently traverses the material grammar for both turns. Lean's
`mixed_coverage_complete` proves that the pruning in this traversal cannot
skip a layout in the exact-material grammar. Use
`make replay-mixed MIXED_RED_KINGS=1` (or 0, 2, 3) after verifying the same
CHK1/CHK2 inputs. One slice is held at a time; no color-flipped copy is included.

The native checker accepted all three additional king splits:

| Red:white kings | Positions | Unique transitions | Boundary transitions | Replay |
| --- | ---: | ---: | ---: | ---: |
| 1:3 | 7,048,160 | 32,493,598 | 3,173,829 | 122 s |
| 2:2 | 10,572,240 | 49,463,144 | 4,793,352 | 184 s |
| 3:1 | 7,048,160 | 36,040,668 | 2,392,842 | 124 s |

Peak resident memory was 3.39 GiB. All three together add 24,668,560
checked positions and 117,997,410 transitions. Changing the 1:3 file's
header to claim the 3:1 split (the same row count) failed the coverage
check. `make replay-mixed-all` runs each signature in sequence. These
remain board-only certificates, not certificates for arbitrary draw histories.

Material order is justified in Lean by `ordered_material_transition`.
The native stitcher's lower tables must have been independently verified
under the same rule model before using it. At future scale, store and index
lower dependencies by signature rather than loading every previous certificate.

## Separate clock-policy verification target

`build/tablebase 4 --clock-summary` conservatively bounds consecutive
quiet plies over a ranked board-only policy. It measured a maximum 38 for
the 11,264,642 decisive entries through four pieces; their maximum total
rank can still be 109. A win selects a strictly lower-rank opponent loss;
at a loss we account for every reply. Captures and man advances reset the
quiet counter. The native measurement did not replay the per-state clock
witnesses in Lean.

`ClockTransfer.lean` proves that an abstract board certificate equipped
with these quiet-budget witnesses transfers decisive outcomes to fresh
history. It keeps a separate strictly descending rank to prevent repetitions,
and does not assume that the total rank is below 80. Combining the theorem
with a replay of the actual per-state witnesses is a next milestone. It does
not describe a position in an arbitrarily old match.

CHK4 adds a 32-bit quiet-lead word to each CHK1 record. The separate Lean
clock replay checks the W/L/D certificate and coverage, then requires every
decisive row's lead to be below 80. For a chosen Win witness and every
possible reply at a Loss, a reversible turn must reduce the lead by at
least one, while a capture or uncrowned-man advance may reset the lead.
The progress flag is reconstructed from Lean's move generator, not read
from the certificate. `ClockSlice.lean` proves the bridge from checked local
obligations to a clock plan on a closed slice. The compiler-run evidence
remains separate from the kernel proof of this implication.

A second, sparse witness format records the selected action at a winning
node and every response at a losing node. For the four-piece 109-ply
benchmark, the independent Lean executable checked 13,350 policy states
and 20,090 required actions, with a maximum quiet lead of 33. The kernel-
checked theorem `support_force` states why such a partial decisive support
suffices, conditional on the local checks. The benchmark's large sparse
file itself was replayed by the Lean executable, not kernel-normalized.

The full CHK4 replay passed 14,722,180 positions and 49,383,794 unique
transitions in 3 minutes 31 seconds on this computer. The maximum lead was
38. A small negative test reduced a required lead to zero and the checker
rejected that row. This proves neither arbitrary inherited-history outcomes
nor completeness beyond the four-piece scope.

## Sparse clock policy across mixed material

The 2:2 five-piece slice has a board-only maximum rank of 148 for a
loss and 147 for a win. `make replay-mixed-clock-witness` selects a
maximal-rank winning row and searches only descending ranks. It imports
CHK1, CHK2 and CHK5 labels, including lower-material captures and
all-king promotions. Selection considers the maximum consecutive quiet
plies along each branch, not the total rank. The machine-readable witness
retains the chosen move at wins and every legal reply at losses.

For root 73619730926, the native Lean checker regenerated and accepted
994,773 policy states and 1,876,943 required actions. No branch needs
more than 70 consecutive quiet plies. Removing the root's chosen child
was rejected. This establishes the tested strategy from a fresh history
under the model; it is not a result for all histories of that board or
all five-piece positions.

## File-backed dependency cache

CHIX is a local acceleration cache, not a new certificate. It stores
the source magic and material word after its own four-byte magic, then
strictly increasing pairs of 64-bit wire key and 32-bit tagged rank.
The original verified CHK files remain the source of truth. Use
`make audit-dependency-index` to build the three indexes and compare
every key, outcome, and rank with the original; an altered rank fails.
The C++ consumer uses a read-only mapping and does not make a per-row
heap object for indexed dependencies. Treat the mapped files as immutable
while the producer is using them.

The audit compared 39,416,660 rows across the four-piece, all-king, and
mixed 2:2 dependencies. Both lookup paths generated byte-identical
147-ply witness files in same-machine measurements. Peak RSS for this
producer run fell from 1,208,352 to 649,964 KiB (about 46% lower);
wall time was 13.1 versus 9.8 seconds in these local runs. This includes
file-backed pages in RSS and is not a guaranteed speedup or any increase
in solved game coverage. Keep the Lean replay independent of CHIX.

### Both colours and the first two-man slice

CHK6 uses the same 12-byte row as CHK5. Its material word is the number
of **white** kings (0–3) alongside one white man; the remaining kings
are red. The producer generates the white layouts directly rather than
importing colour-flipped labels. The side-parameterized Lean checker
enumerates both sides to move and checks all transitions against the
independently enumerated four-piece and five-king dependencies. The
optional NumPy diagnostic `checkers/mirror_audit.py` compares ranks and
outcomes under 180-degree rotation and colour exchange. This comparison is
not required by the checker and does not establish a general symmetry
theorem.

CHK7 mode 0 is one red man versus one white man and three white kings.
The exact size is `2*(28*28-24)*choose(30,3) = 6,171,200`: the men each
have 28 allowed squares, including 24 inadmissible collisions, and then any
three remaining squares hold the kings. Captures lead to CHK1. A quiet
red promotion leads to CHK6 mode 3; a quiet white promotion leads to CHK3.
Every other continuation stays in CHK7. The checker reports each boundary
category separately and rejects any missing successor. The theorem
`lookup_for_two_man_board` ties the executable traversal to the actual
encoded board under explicit square-legality and material hypotheses.

Reproduce with `make replay-mixed-white-all` and
`make replay-two-man-seed` after checking their prerequisite certificates.
Compiled replay checks board-only certificates. It is neither
kernel reduction of millions of rows nor classification for arbitrary
WCDF draw-claim histories.

A separate `checkers/dense_seed.py` cache indexes each man pairing, colex
rank of the three king squares after removing the occupied man squares,
and turn. It round-trips every seed key's outcome and rank using one
byte per row (6,171,200 bytes versus 74,054,408 including the CHK7
header). This 12-fold size improvement applies to a rank-bounded slice,
not to arbitrary five-piece material or to history keys. Neither the cache
nor the Python diagnostic is a substitute for certificate replay.

`DenseRank.lean` proves the address formula injective on valid seed layouts
and bounded strictly below 6,171,200. It includes the removal of the two
men's squares before ranking the king triple, and kernel-checks the
agreement of the closed formulas with triangular and tetrahedral
recurrences on their used range. The wire decoder and runtime cache
contents are still checked separately.

The optional `make replay-dense-seed` path uses the packed cache for
live Lean lookups. It streams the raw seed records without inflating
them into a hash map, detects collisions by checking each used address,
checks every stored tag against the raw record, and replays the same
value obligations. The dependency tables are still hash maps. This
checker trades repeated indexing work for less retained memory; it is
not a faster producer or a claim of scalable full-game coverage.

CHK7 modes 0–3 now specify the number of red kings accompanying one
uncrowned man of each colour. Mode 0 is unchanged. The declared row
counts are 6,171,200 for modes 0 and 3, and 18,513,600 for modes 1
and 2. The two noncapture promotion dependencies are the white-man
slice with `3-mode` white kings (Red promotes) and the red-man slice
with `mode` red kings (White promotes). The checker rejects swapped or
wrong-mode dependencies before replay. The kernel completeness proof
now handles both king counts. The packed cache remains mode 0 only.

`RankCut.lean` proves a separate fresh-history transfer rule that checks
only decisive rows with rank below the quiet limit. Recursive witness
or reply edges strictly reduce rank, so a strategy in that cut cannot
reach a higher-ranked row. The condition is stated against the actual
history model's underlying board arena; it is not automatic for
synthetic terminal conventions. Markers outside the cut carry no new
draw result.

For a separate history-aware test, `make replay-two-man-clock-witness`
produces a winning policy from CHK7 mode 0. The compiled Lean checker
replayed all 82 support states and 91 required actions for root
70360081001, with board rank 25 and maximum quiet lead four. A smaller
independent root 68749201205 has an eight-state policy whose certificate
and fresh-history win are kernel-checked in `TwoManFresh.lean`. Neither
result settles arbitrary histories, nor is the board rank an asserted
history-aware optimal distance.

The larger enumeration is a scaling pilot, not an extrapolated solve.
With the simple legality conditions of no uncrowned men on their own
crowning row and 1–12 pieces per side, there are 180,145,453,689,776,373,760
board-and-turn candidates at exactly 24 pieces. This deliberately loose
structural count does not identify opening-reachable positions and is
not a storage lower bound. It illustrates why flat enumeration is not
the full-game plan.

### Several men on the same side

CHK8 mode `8*m+4*c+k` means `m` uncrowned men and `k` kings of
colour `c` (0 red, 1 white), against `5-m-k` kings. Here
`2 ≤ m ≤ 4` and the opponent has at least one king. The coverage
checker independently walks all squares with exact remaining material.
`lookup_for_same_board` proves coverage for boards with the specified
square contents and crown-row constraints, for either side to move.
Captures go to CHK1; a promotion preserves piece count and removes
one uncrowned man, so the required dependency has `m-1` men and
`k+1` friendly kings. It is a CHK5/6 dependency at `m=2` and a
previously replayed CHK8 signature otherwise. The file shape is
`2 * C(28,m) * C(32-m,5-m) * C(5-m,k)` records. No assumption about
opening reachability or histories is needed for these board-only tests.

A strictly descending certified policy does not need a wholly fresh
history. `LiveHistoryCut.lean` proves sound reuse when the existing
quiet clock plus the bound on additional quiet play fits, and no
position strictly below the current strategy rank occurs twice in the
retained history. At a losing state all legal replies descend, which
is what makes this sufficient even though a third-occurrence claim is
prospective. Repeated positions at higher ranks do not invalidate the
guard. The guard is sufficient, not necessary; a rejection is not a
draw result. `LiveHistoryFixture.lean` checks a real five-turn two-king
trace (from an endgame start) with an earlier repeated position. The
older all-distinct guard rejects; the new guard accepts, and the
resulting win lifts to the trace arena.

The witness checker optionally takes a chronological trace file: one
initial canonical key, then `key,progress` lines, with progress either
0 or 1. It validates every move and progress bit before computing the
guard; it never trusts an asserted quiet count or prior list. A
declined guard intentionally leaves the history value unknown. The
durable regression proves that the old two-king draw/forced-loss pair
is separated by this test, rather than treating repetition as irrelevant
everywhere.

### Mixed colours with three or more men

CHK9 stores a five-piece signature `(rm,rk,wm,wk)` in its mode word
as `512*rm+64*rk+8*wm+wk`. It has both colours of man and at least
three men in total. The producer enumerates red and white man-square
sets, then the king squares and colours. The checker independently
enumerates canonical layouts by exact counts. The kernel lemmas
`material_coverage_complete` and `lookup_for_material_board` tie that
walk to the actual board encoding for either turn. Captures descend to
CHK1; the two individually checked promotion inputs are CHK7, CHK8 or
lower-men CHK9 slices. The decoder checks full header words, not only
their least significant byte. The 16 signatures contain 103,363,344
board-and-turn rows, without histories or a reachability claim.

`make replay-multi-clock-witness` follows promotion dependencies
transitively, not just one promotion from the root. For CHK9 signature
1022, the fresh-history root 70359716397 (board rank 31) passed
compiled Lean replay across 168 policy positions and 191 required
actions, with maximum quiet lead six. This is a single fresh-history
win, not a classification of other live histories or a preferred
distance under the draw rules.

`checkers/frame_archive.py` is an optional storage experiment, not a
proof format. It stores a sorted CHIX index in independently compressed
frames with a first-key directory. The audit compares every decompressed
record with the original and checks 10,000 deterministic random lookups.
On the 8,068,032-row 1022 index, 256-row frames used 22,134,820 of
96,816,396 bytes and took about 0.12 seconds for the sampled lookups;
4096-row frames used 17,054,694 bytes but took about 0.66 seconds.
The Lean verifier continues to use ordinary certificates. No full-game
storage or speed claim follows from this sample.

### Six-piece pilot

CK10 modes 1 and 5 hold exactly six kings, one on one side and five
on the other, and both turns. Each mode contains 10,874,304 rows.
Keys still append base-128 square digits and then the turn.
`PackedBounds.lean` proves that five or fewer pieces fall below
`2^43` and six pieces reach that threshold. `WireSixKings.lean`
checks round-trip canonicality, full layout coverage, and every
certificate step. The only cross-boundary moves are captures, checked
against the independent CHK2 kings-only data. `SixKingFresh.lean`
kernel-checks a twelve-row policy that wins from a separate six-piece
fresh history, without asserting that the board-only tables apply to
all draw-claim histories.

The optional CHIX path in the six-piece scan reads an already audited,
sorted five-king dependency from a byte array instead of inflating it
into a hash table. A binary search hit is proved to identify the exact
requested key; missing dependencies still reject a replay. Audit the
index against the raw checked CHK2 file before using it.
