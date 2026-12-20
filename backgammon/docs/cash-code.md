# Deciding and attaining unrestricted money guarantees

The [security theorem](attainment.md) has a terminating **exact rational algorithm**, including the two opposed policies. This is a computability result. We have not evaluated this global search at the ordinary starting position.

## Inputs and outputs

In namespace `DoubleSix.Cash.Code`, j selects ordinary (false) or Jacoby (true) scoring, i selects player 0 (false) or player 1 (true), and size is `⟨15,rfl⟩ : DoubleSix.Enumerate.Fifteen`. Keeping size an argument avoids evaluating an astronomical closed constant when compiling the library. The state s is a validated live unlocked board, roller and ownership. A raw instruction tree t specifies the starting phase. Its rational value is in the indicated player's signs per current stake. For dollars multiply by the stake. For a take in progress retain the pre-take stake through the raise instruction.

| Root constructor | Phase |
|---|---|
| `opening j` | Fresh uniform draw of 30 unequal ordered pairs with mandatory checker play |
| `compile j s` | Pre-roll with offer if permitted |
| `roll j s` | Mandatory dice, including after declining to offer |
| `checker j s r` | Valid ordered pair r already seen |
| `offer j s` | Pending valid offer |
| `Raw.raise (roll j (afterTake s))` | Valid take followed by compulsory dice |

The [compiler proof](../DoubleSix/CashCompile.lean) gives equality of whole trees, retaining action order and ties. [Rational arithmetic](../DoubleSix/CashRaw.lean) reproduces the real-valued prices, ordinary iterates, charged iterates and all strict tests.

* `price j size i t` is the **largest safe guarantee**, using the [extremal search](extremal.md). The two prices in a common orientation are this result for player 0 and the negative result for player 1.
* `agree j size t` decides existence of a saddle with defined payoffs against all unilateral deviations. The test can be true locally even without a proof of global uniqueness.
* `controller j size i` is an executable deterministic strategy. Start at `none`. At a fork owned by i call `choose c t` on the controller. True selects the first child, e.g. roll or pass. Observe every edge, including those chosen by the opponent, and call `update c t b` with its bit b. Unary edges use true. Each next-state edge leads to a new compiled turn. Each player has separate memory c.

The [specification](../DoubleSix/CashCode.lean) contains `actions` matching both calls to the certified actor at **every** memory, `attains` proving security and optimality, `test_saddle` for all valid phases and `start` for the ordinary opening. No equality assumption is needed to run either policy.

[Checker decoding](../DoubleSix/CashTrace.lean) returns `play j size s r c`, a complete trace including the board after movement, with a proof that the trace satisfies the mandatory dice rules. Each internal decision on its route is the certified actor's choice with unchanged memory. The opponent still watches the route. `pre` and `reply` return the chosen subtree. With fresh memory the chosen alternatives have exactly the root price. After switching to the reserve the policy instead protects its original guarantee.

The [single-pass alternative](sweep.md) replaces the fee and horizon search with a decreasing sequence of charges. It includes an explicit bound on the tail of signed payouts.

## Termination and costs

First compute the signed extremal vector a. Then enumerate n and k by pairing natural numbers. Evaluate \(G_d^n(-4)\) for \(d=1/(k+1)\). The [search predicate](../DoubleSix/CashSearch.lean) checks that every coordinate is strictly above the floor and both strict comparison implications hold at every branch. The [precision theorem](../DoubleSix/CashFee.lean) provides a successful pair by convergence at zero charge followed by continuity of a finite iterate along the reciprocal sequence. `Nat.find` is justified by this proof. [Controller instructions](../DoubleSix/CashActions.lean) use that pair with rational arithmetic in every mode.

For D states and L instructions over all roots, one tabulated sweep needs O(L) rational operations given direct indexing. A single trial can use O(nL) operations plus a bottom-up evaluation of both vectors, caching child prices at forks. This does not include bit costs, constructing the valid domain, the extremal price search or all earlier trials. The direct reference definitions use functions with repeated recursive evaluation and can cost exponentially more than tabulation. Neither the paired search nor the prior global extremal search has a small proved stopping index. The board count alone rules out explicit tables on this host. The smaller [computed examples](safe-money.md) use independent interval certificates.

```sh
lake build DoubleSix.CashTrace
```
