# Certificates for an unbounded money cube

This is a distinct model from a capped money game. With one, two or three **original** checkers per player, retain usual gammon and backgammon scoring. Use no automatic doubles, beavers, raccoons or cube cap. Two versions of the initial centered cube are supported, ordinary and Jacoby. The issue is the [failure of integrability](theory.md) in the general unbounded model.

## Precise claim and limitations

The certificate is designed to prove the following statements, conditional on **all three** scans passing for the chosen checker count.

1. The proposed pure policy pair has finite expected final stake from every state. Its signed monetary expectation exists.
2. Neither player can gain more than the local bracket width per unit of current stake against this policy by deviating, **whenever the deviating profile has a defined expectation**. Even a deviation with a favorable infinite part and finite unfavorable part is ruled out. In particular this holds against any opponent who limits their own offers to a finite stake.
3. No ordinary zero-sum payoff is silently assigned to a profile with two infinite parts. This certificate does not show such profiles are absent. It yields a conditional security guarantee, not an unrestricted minimax theorem with a real payoff for every profile.

A player with a policy to double up to some finite level can still be offered one additional double by the opponent. Further accepted doubles require the former player's consent as the new cube owner and offerer. Stakes stay bounded in such a deviation.

## 1. Local inequalities in current-stake units

Fix a roller-relative position s and right r among 0 (theirs), 1 (ours), 2 (center), 3 (Jacoby center). Swapping players interchanges rights 0 and 1. Write S=2^28 and divide all stored integers by S. At any roll, successor values are for the opponent. A terminal successor has value −1, −2 or −3, with a centered Jacoby terminal always −1. Form

    rLow(r)  = −mean_d min_c U(successor,swap(r))
    rHigh(r) = −mean_d min_c L(successor,swap(r)).

The average is over 36 ordered rolls. At right 0 demand L ≤ rLow and U ≥ rHigh. With an available offer set dLow=min(1,2L(s,0)), dHigh=min(1,2U(s,0)). Then require

    L ≤ max(rLow,dLow),     U ≥ max(rHigh,dHigh),     −3 ≤ L ≤ U ≤ 3.

A take returns the original roller to a roll with right 0 at twice the stake. The solver iterates outward rounded intervals and intersects with prior ones. The verifier checks the displayed inequalities without rounding. Only the certificate matters. No convergence or fixed-point uniqueness for the normalized equations is assumed.

Use the following deterministic choices, including for the witness checks.

* Minimize the opponent's U after every roll. Ties use the smallest integer successor ID, with terminal IDs 0,1,2 denoting single, gammon and backgammon losses. Traces yielding the same ID have identical effects.
* Double iff dLow > rLow, when allowed. For the response, take iff 2U(s,0) ≤ 1.
* After a take use checker policy 0. On the opening use the applicable centered checker field without a pre-roll offer.

The policy guarantees a one-step lower bound for the designated player, who can be either color. At a pre-roll let X be L if designated to roll and −U if the other player rolls. Conditional on history, the expected next X times its stake, or the terminal payoff if ended, is at least the current stake times X. For a designated roller following the prescribed action this follows from lower comparisons, for an opposing roller from upper comparisons and the prescribed response. All alternatives, including nonoptimal opposing offers and checker moves, are covered. The inequalities iterate to every finite horizon, since at most one accepted offer can occur per turn.

## 2. Finiteness for the policy pair

For the two owned rights the second certificate supplies h≥1, scaled by 16, for the expected multiplier of final stake when both follow the policy. Pass or bear-off ends with multiplier 1 measured just before that event. A take multiplies the subsequent roll expectation by 2. Verify h ≥ the average of the successor h after these deterministic choices, with the terminal and take conventions above. Thus the expected stake stopped at any finite horizon is at most the current stake times h. The stake is nondecreasing, so monotone convergence gives a finite bound at termination. Before the first double the centered stake stays unchanged. At most a factor 2 is needed to enter the owned bound. More precisely, a first take leads directly to the right-0 roll measured by its h. The expected absolute terminal payoff is at most three times the expected final stake.

## 3. A positive-probability rank for unilateral play

The previous inequality need not hold against an adversary maximizing stake. A separate finite-horizon witness suffices. For owned rights, rank states relative to a designated policy follower. A **positive integer rank** k certifies conditional probability at least 36^−k of a win against every opponent, regardless of prior history. Zero means no claim. Treat immediate designated wins as success and immediate losses as failure. For continuation after a roll use only successors of strictly smaller positive rank. Verify by induction as follows.

* When the designated player moves, there must be at least one ordered roll for which the prescribed play succeeds or reaches such a successor. When the opponent moves, there must be a roll for which **every** legal endpoint does so.
* For an offered double by the designated player, passing already gives the required win, and the favorable roll must exist after a take. For a possible offer by the opponent, both the no-offer path and prescribed response must work. A pass by the designated player fails this test.
* Demand positive rank at every owned state with X>0. Additional positive ranks, even for states with X≤0, are checked too. The same favorable roll need not work in different branches.

Thus with K the largest verified rank, every owned positive X has conditional win probability at least p=36^−K. This is a qualitative proof, with no estimate based on sampling.

## 4. Removal of the horizon

Fix unit starting stake, designate one player, and let A and B be the nonnegative positive and negative parts of their terminal reward. Let Aₙ and Bₙ denote expectations of those parts earned by turn n, and let T be the time of completion. Then

    X₀ ≤ Aₙ − Bₙ + E[1_{T>n} cₙ Xₙ].

If E[A] is finite, the positive part of the last term is at most

    3 Pr(T>n) + (3/p) (E[A] − Aₙ).

Indeed any centered survivor has unit stake. On an owned positive-X survivor, a future win pays at least cₙ because stakes never fall. Condition on the full history and use the rank bound. Uniform stopping and monotone convergence send both errors to zero. This forces E[B] finite and E[A]−E[B] ≥ X₀. If E[A] is infinite and E[B] finite, the lower inequality is automatic. The case of two infinite parts has no ordinary expectation. Applying the result for either designated player, and using pair finiteness, proves the stated bracket and conditional deviation guarantees. Arbitrary starting stakes scale the proof by homogeneity. Post-roll states are handled by the same min/max and an initial finite choice.

## Wire format

Use the same side IDs and raw offsets in **records** as in [contact.md](contact.md). Each live record has eight signed little-endian int32 fields, L then U for each of the four rights. Stake records have four int32 fields in units of 1/16. Rank records have four uint8 fields. Both use index 2r+b, with r the ownership bit and b=1 if the designated player rolls. Duplicate roles in the pair witness are intentional. The first three non-live equity records are terminal scores and the corresponding stake records are 1. Padding is excluded from position counts. All legal states must be scanned, even if not reachable from a particular opening.
