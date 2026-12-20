# Achieving the extremal money guarantees

## Statement and scope

Let Bᵢ contain the strategies of player i that stop offering beyond some personally chosen finite exponent. Let Sᵢ contain all strategies that give a finite uniform bound on expected **final stake** against any opposing play, in units of initial stake. The ordinary expectation of signed winnings is well defined if either player belongs to Sᵢ. There are [legal unrestricted pairs](last-checker.md) for which it is undefined.

Let a and b be the least and greatest solutions of the [normalized equations](unlimited.md). They exist, are rational and have [finite certificates](extremal.md). For every starting state the following lower and upper values hold in initial-stake units.

    max over σ in S₀ of inf over τ in S₁ of E[G] = a
    min over τ in S₁ of sup over σ in S₀ of E[G] = b

The outer extrema are achieved by strategies safe against **arbitrary** opponents. In fact those strategies secure their respective bounds even if the other side has no restriction. This statement allows a < b. Where a=b, the two prescriptions give a saddle point in the safe strategy classes. The values of the two Bᵢ optimizations are the same a and b as limits, without an assertion of attainment in Bᵢ. None of these conclusions extends ordinary expectation to the product of all unrestricted strategies.

The proof works with the full board, with or without Jacoby. It supplies an algorithm conditional only on finite but potentially enormous work. No full-sized numerical value or result of the global uniqueness comparison is asserted. The separate [small numerical charts](safe-money.md) use a computable margin test in place of rational tables for the full space.

## How to play

Use the maximizing player's own signs throughout. For player 1 exchange minimum with maximum and negate terminal prices, giving T(x)=−F(−x). For player 0 use T=F. Write x for the least solution in these signs. The gate checker supplies an auxiliary w and n satisfying

    w < x,    w < T(w),    w ≤ Tⁿ(−3).

Binary comparisons have a common weak ordering at both x and w. Whenever input A is strictly below input B at x, B evaluated at w is still at least A evaluated at x. The [witness existence proof](../DoubleSix/Strict.lean) can meet both requirements, since every strict comparison at x has a neighborhood where the inequalities hold. There are only finitely many gates.

1. At one's own decisions choose an input maximizing both tables. This is a genuine optimum at x, with ties broken by w.
2. At an opposing minimum, retain every x-optimal branch. If the opponent chooses a strictly worse branch for them, switch permanently. The rest of that turn uses the maximizing choices for w.
3. At the next pre-roll use the n-turn lower strategy obtained by backward induction from −3, then never offer and pass all future offers. This last mode has absolute payoff at most three current stakes. An unaccepted offer ends the game at the old stake and a take never comes from this last mode.

At an opponent gate, selecting a branch worth B(x)>A(x) triggers the switch. Its guarantee is at least B(w)≥A(x), by the finite continuation bound and the separation test. This accounts for a loss-making opponent choice where it actually occurs, including before a roll. A checker menu may be encoded as nested binary gates. An observed legal checker trace identifies a path through that menu. An internal strict loss occurs exactly when the trace is globally suboptimal, since all comparisons in this menu have the same controller. No hidden knowledge of the opponent's future choices is needed.

These prescriptions are designed from each queried root. A bounded fallback after a deviation need not still be optimal in every subgame considered afresh. This distinction matters for the stronger requirement of a single subgame-perfect prescription with the same safety property.

## Expected stakes and security

Set h=x−w>0 and d=minᵢ(T(w)ᵢ−wᵢ)>0. Weight each surviving path by probability times current stake. The future weight due to a retained turn, measured with h, is at most h−d. At an optimizing gate, the common choice realizes both x and w. At an opponent gate a retained choice realizes its x minimum and is at least the w minimum. Hence its difference is at most the node difference. At a switch no future monitored weight remains. Payments and terminal exits also have zero future monitored weight. Dice averages and multiplication by two after a take preserve the inequalities. At the root the difference is x−T(w)≤h−d.

Let Aₖ(f) be the sum of probability times stake times f over live, unswitched histories after k turns. Charge the entire payoff of an exit, even one followed by a fallback, to that exit's turn. Call its two expected positive and negative parts uₖ and vₖ. Gate induction gives, for a finite C independent of opposing play,

    Aₖ₊₁(h) + d Aₖ(1) ≤ Aₖ(h)
    Aₖ(x) ≤ uₖ − vₖ + Aₖ₊₁(x)
    uₖ + vₖ ≤ C Aₖ(1).

For example, one may take C=3·2ⁿ⁺¹ since the current turn has at most one take before a switch and the fallback allows at most n further takes. This bounds the sum of monitored masses by h(start)/d. Since |x|≤3, the residual vanishes. Both reward parts are summable, with total absolute expectation bounded uniformly by C h(start)/d. In money play the absolute payoff is at least the final stake, proving safety. Summation proves the signed guarantee x(start). Histories entering the no-offer mode terminate almost surely by the standard stopping proof.

There is a stronger uniform estimate. With M=max h+d and ρ=1−d/M in (0,1), the first inequality gives Aₖ₊₁(h)≤ρ Aₖ(h). Thus

    Aₖ(1) + uₖ + vₖ ≤ (1+C) h(start) ρᵏ / d.

In particular the exit contribution remaining at k is bounded by a geometric tail independently of the opponent. Because exit at k can pay at most 3·2ᵏ⁺ⁿ⁺¹, there exists η>0 with 2^η ρ<1 and uniformly bounded (1+η)-moment of the payout. This last moment implication is a paper deduction.

## Why the bounds cannot be improved within the safe classes

For any fixed safe maximizing strategy use the minimizing replies from a at every opponent node. This gives a nonincreasing expected continuation in absolute stake units, regardless of the maximizing choices. The residual on live histories tends to zero by domination by three times final stake, integrable for this fixed pair. The expected payoff is at most a. These particular minimizing replies need not themselves be safe against other players.

To recover the same infimum using only safe responses, truncate the replies at stake exponent k and switch to no-offer, pass-all. The resulting strategy has a finite personal limit. Couple the paths until the switch. On the event of reaching the cutoff the absolute difference in realized payoff is bounded by six times the original final stake. This event tends to the empty set almost surely. Dominated convergence now proves the infimum is at most a. The reverse bound holds by the prescription above. Reverse the roles and use b for the other equality. This argument uses pointwise convergence against one fixed strategy, so it needs no uniform integrability assumption on all of Sᵢ.

## Verification boundary

The primary [Lean theorem](../DoubleSix/Attainment.lean) identifies the extremal and personal-limit guarantees and proves attainment in a weighted tree semantics. [Plan](../DoubleSix/Plan.lean) constructs the finite continuation and [Monitor](../DoubleSix/Monitor.lean) selects the guarded actions in the compiled rational circuit. The circuit's [game interpretation](../DoubleSix/Circuit.lean) and dual keep all scaling coefficients nonnegative. [Flow](../DoubleSix/Flow.lean) permits arbitrary opponent decisions and real mixtures. [Process](../DoubleSix/Process.lean) adds weighted histories after each response, allows distinct choices at repeated states and proves the set of plays nonempty. [Integrable](../DoubleSix/Integrable.lean) proves both series summable, a common bound and the guarantee. [Geometric](../DoubleSix/Geometric.lean) proves the geometric envelope.

In this semantics a no-offer exit is allowed **any** pair of expected positive and negative parts with sum at most three. The model treats it conservatively, without constructing its underlying probability space. The correspondence to ordinary histories via weighting by stake, the elementary no-offer bound and the truncation argument for arbitrary safe classes above are paper arguments. Lean does not run a numerical full-sized search or replay the large native tables.
