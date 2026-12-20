# Cubeful six-point homes

The [exact four-field solution](vault.md#all-standard-six-point-homes) covers this entire domain. The narrower storage here is still useful for random access and for predicting which comparisons need literal prices in the exact replay.

Every checker still active is at own distance 1 through 6. The original count remains fifteen on each side. Lacking opposing checkers in its own home, a player can always move. For games with a stake, divide the expected signed points by the current stake. All wins count either one or two stakes, except that Jacoby always scores one before the first accepted double. A gammon occurs exactly if the loser has all fifteen still active. A backgammon is impossible. Every continuation has bounded length. In particular doubling once per ordinary turn gives bounded absolute winnings, even with no cap.

The normalized fields use relative ownership. The two owned fields form a closed pair. The player on roll can never offer if the opponent owns, and after any take the original roller must roll at opponent ownership. Thus the ordinary and Jacoby centered fields can be solved separately, using the same ownership result. The difference between the two centered variants vanishes once each has borne off a checker.

## One endpoint per field

Use S=16,383 and signed int16 upper endpoints U. Index r=0 for opponent ownership, r=1 for roller ownership. A centered file supplies one more field r=C. Let σ interchange 0 and 1 and fix C. Define

    A_r(X) = − Σ_d w_d min_t X_{σ(r)}(b,t) / 36

where a is the roller, b the other side and t an endpoint for a after roll d. The unordered rolls have weights 1 or 2. Terminal records X(b,0) equal −S or −2S with the scoring above. Write D(x)=min(S,2x). Reconstruct missing integers by

    L_0 = floor(A_0(U))
    L_r = max(floor(A_r(U)), D(L_0))  for r=1,C.

These are lower barriers against U by construction. The verifier requires

    L_r ≤ U_r,    −2S ≤ L_r,    U_r ≤ 2S
    36 U_r ≥ 36 A_r(L)
    U_r ≥ D(U_0)                       for r=1,C.

It also checks the terminal row and padding. There are no floating point operations in these tests. For the ownership pass it first computes the lower endpoints in a transient byte difference array, rejecting overflow. Then it checks all upper inequalities. A centered scan uses the independently verified owned file. It recomputes L₀ from U₁ as needed and validates both boundaries for its new field. The verifier reads a graph generated independently by the [Python reference checker](../src/verify.py), using a different representation from the C++ solver. In the home region every die has a move until the terminal. Early finish leaves only the same empty board, regardless of order. This justifies absorbing the empty board for this graph. It does not justify that simplification with contact.

To see the guarantee, induct on total remaining pips. The roller obtains at least the negative of the chosen successor's upper bound by following its own lower policy after the next turn. The opponent's prescribed reply bounds the result from above by the maximum of roll and offer upper expressions. At a take the move to right 0 occurs at the same board but has no further offer, so the rolling expression is available before the other fields. A strategy minimizing opponent U conditional on each roll, offering when D(L₀) beats the roll floor, and taking when 2U₀≤S therefore has security error at most (U−L)/S per current stake. This includes re-doubles. An immediate accepted double changes the stake. When quoting accuracy at the response phase in the old stake, allow twice the owned width. Averaging bounds for a known roll uses the post-roll choices only and omits the pre-roll offer. No recursion cycle or limiting convention is needed here.

## Data and use

The same IDs as [cubeless homes](certificates.md) are used. The raw layout has n=54,264 rows (opponent) of n columns (roller), including padding. The owned file stores two little-endian int16 fields at byte offset 4(bn+a), in order 0 then 1. The centered file stores one int16 at offset 2(bn+a). Lower bounds are reconstructed from upper fields alone. This saves two bytes per owned pair and one byte per center pair compared with persisting the solver's working differences. A completed checkpoint records the leading square. Its differences can be recomputed on resume. Always reverify final results.

```sh
make owned-home
make verify-owned-home
sha256sum -c certs/owners.sha256
python3 src/home_query.py build/c15.bin 6,6 6,6 --cube ours --dice 2 1
# Once the owned certificate is verified
make center-home KIND=center
make verify-center-home KIND=center
python3 src/home_query.py build/c15.bin 6,6 6,6 --cube center --center-file build/center15.bin
# Select KIND=jacoby and --cube jacoby for the variant.
```

After interruption, `build/homecube 15 build/c15.bin resume` restarts ownership. A center restart uses `build/homecube 15 build/center15.bin center build/c15.bin resume`. The optional [codec](storage.md) packs each matrix with word size 2 and respectively 2 or 1 fields. The query also accepts those DSC1 files directly when `build/codec` is available. The dice option always means that the player already chose to roll at this cube. After a take query with `--cube theirs`.

[Owned measurements](../benchmarks/c15.txt) and [both verification passes](../benchmarks/check-c15.txt) give 5,888,946,338 live owned values with maximum width 40/16,383. The terminal and padding row are excluded. The large scans are independently executable checks external to Lean.

The [ordinary center scan](../benchmarks/check-center15.txt) passed both tests on 2,944,473,169 additional live entries, also with maximum width 40/16,383. The [lossless archive](../benchmarks/pack-center15.txt) occupies 3,111,536,909 bytes locally. A complete first decode matched the raw file byte for byte and a second matched its [raw-file digest](../certs/center15.sha256). Use the same ownership file as in its check.

The [Jacoby center scan](../benchmarks/check-jacoby15.txt) independently checked a further 2,944,473,169 live fields, also at width ≤40/16,383. The [41,186,192-byte difference file](../certs/jacoby15.delta.dsc) is relative to the exact ordinary center matrix identified by [its raw digest](../certs/center15.sha256). It saves a full second solve. After verifying the ordinary owner and center files and building the codec, either reconstruct and scan Jacoby, or query compressed inputs directly.

```sh
build/codec pack 54264 2 1 build/center15.bin build/center15.dsc
build/codec delta-unpack build/center15.dsc certs/jacoby15.delta.dsc >build/jacoby15.bin
sha256sum -c certs/jacoby15.sha256
make verify-center-home KIND=jacoby
python3 src/home_query.py build/c15.bin 6,6 6,6 --cube jacoby \
    --center-file build/center15.dsc --jacoby-delta certs/jacoby15.delta.dsc
```

Replacing build/c15.bin by its two-field DSC1 archive also works in the query. Verification reads raw inputs. All four fields together cover 11,777,892,676 live values. The count includes positions shared by multiple cube contexts, not that many different board layouts.
