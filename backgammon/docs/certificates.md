# Six-point certificates

## Domain and numbering

Each player has already borne off all but at most n of the original fifteen checkers. All remaining checkers are within their respective homes. Boards are multisets, with repetitions, of 1…6. Sort by total pips, breaking ties by the number written with the count at point p in nibble p−1, least significant first. This gives dense IDs starting at 0 (empty), in total binomial(n+6,6). Store the roller's ID first in text. Do not reuse IDs across different n.

The nonempty side can always play a die. If any checker is at least the die distance from off, just such checkers are movable. Otherwise exactly a farthest checker bears off. Once exhausted, pad with zero-to-zero steps **only in the endpoint computation**. For a non-double either both dice are used or an early finish yields empty. If any early finish violates maximal usage, just one checker remained and the two-step alternative must also finish. If higher-die precedence intervenes, both endpoints are empty. Thus padding preserves precisely the set of legal endpoints. To recover legal traces use the full rules and filter by endpoint. For distinct dice take the union of both orders; for doubles compose the single-die relation four times.

Every live move lowers pips, and a completed turn lowers pips by at least two unless the only checker was on 1. Thus ceil(pips/2) drops by at least one per live turn. The implementation computes a tighter longest-path budget H over all moves. This proves acyclicity, including both alternating turns and the expanded cube game whenever confined to these homes.

## Text files

ASCII, optionally XZ. Header is `mode n rowCount exponent` with rowCount **including** the empty side. Each subsequent line contains `a b numeratorHex child00 ... child20`, space separated. The denominator S is 36 to the exponent. Child IDs are in lexicographic (d,e) order with 1≤d≤e≤6. A witness per outcome is sufficient because endpoint ties have identical continuation. The independent verifier checks all alternatives. It uses Python integers, sorted lists of individual checkers and direct tuple edits. The solver uses checked 512-bit integers and nibble positions. The two do not share code.

* `time` minimizes expected rolls to finish against no opponent. b=0, a ascending positive. Set T(0)=0. Check 36 T(a)=36 S+Σ w min T(c) in numerator units. Here w is 1 for a double and 2 otherwise. This objective **does not** prescribe generic race play.
* `win` maximizes cubeless win probability against an optimal opponent. For increasing i emit (i,j) for 1≤j<i then (j,i) for 1≤j≤i. Set W(b,0)=0. Check 36 W(a,b)=36 S−Σ w min W(b,c). Terminal payoffs correspond to single wins. For n<15 they also recover ordinary cubeless points by 2W/S−1. Each file stores all live pairs, including unequal material. A stage with maximum side ID i uses only the completed smaller square or the first half of that stage.

S=36^H for time and 36^(2H) for win suffice by backward induction. The exact solver rejects inexact divisions and overflow. Each legal selected endpoint and exact Bellman row imply optimality by induction, even against history-dependent opponents. Files can be checked independently of solver/compiler correctness. The kernel replay uses a separate triangular rank and repacks only win2 values. See the Lean modules for its exact propositions.

## Full cubeless home boards

Raw matrix, little-endian signed 32-bit integers at word offset b·N+a, N the side count including empty, a roller, b opponent. Positive is good for the roller. The unit S=2^30−1 fits twice in an int32. Column a=0 is padding zero. Row b=0 represents a player who just lost. Here F(a,0)=−2 if a still has 15 checkers and −1 otherwise. Backgammons are impossible in these homes. A parameter n below 15 means the other checkers are already off.

For each live pair the checker tests

    |36 M(a,b) + sum_{d≤e} w(d,e) min_{c in Ends(a,d,e)} M(b,c)| ≤ 18.

The 64-bit accumulator suffices even for malformed 32-bit data. This is a local error of at most 1/(2S) from the true Bellman operator applied to M/S. A maximum, minimum, sign flip or convex combination does not expand the largest input error. Write h(x) for longest remaining one-player play over **all** dice and actions. Each full transition reduces h(a)+h(b) by at least one. Inductively the value error is at most (h(a)+h(b))/(2S), globally 33/S points. Intersect with [−2,2]. The same local residual holds when either player's choices are fixed to minimizers of the stored opponent numbers. The same induction against an unrestricted opponent gives security loss ≤66/S. Exact action optimality requires separated intervals or a finer check. For an individual roll a child whose upper endpoint is below every rival's lower endpoint is forced up to equivalent traces.

The Python graph exporter in verify.py writes ASCII magic DSix, little-endian uint32 N, one byte per side for active count, then 21 lists per positive ID, each a little-endian uint16 length followed by that many little-endian uint16 IDs. The residual checker derives the height, reads a read-only matrix and recomputes all minima using these edges. Graph validity rests on independent Python enumeration. Solver and checker rely on ordinary compiler and hardware execution. No kernel replay of the large matrix is implied.

The solver expands the completed square in strata of equal pip count. Compute new roller vs old, old vs new, then new vs new. Dependencies of the first rectangle are in the previous square. Those of the other two are in the first rectangle. Each rectangle is internally parallel. The sidecar records an exclusive side limit after flushing the mapped data every five strata. Resume only with the same build parameters and a matching intact pair of files. Independent replay is required even after a successful resume.
