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
