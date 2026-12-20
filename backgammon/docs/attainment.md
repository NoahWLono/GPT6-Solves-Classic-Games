# Unlimited money play with well-defined unilateral deviations

**Theorem.** Start at any legal live unlocked pre-roll board of standard fifteen-checker backgammon, at any cube right and stake. Use ordinary or Jacoby scoring without automatic doubles, immediate redoubles or beavers. For every such state each player has a **deterministic strategy attaining their best safe guarantee against all opponents**. In signed points for player 0 per initial stake these guarantees are precisely the least and greatest real fixed points of the normalized Bellman equations. This assertion does not require uniqueness. [Lean statement](../DoubleSix/CashStandard.lean) · [full-tree construction](../DoubleSix/CashBoard.lean).

A strategy is *safe from a state* if, against every legal opposing strategy from that state, the absolute terminal award has finite expectation. The controller proved here even supplies a common finite bound independent of the opponent. Unrestricted opponents may use randomization and the entire history. Some pairs of unsafe strategies [have no expected signed payoff](theory.md), despite almost-sure termination. This definition therefore puts a condition on the strategy making the guarantee. It does not assign a value to an undefined payoff.

Let \(a\le b\) be the two extremal solutions, and s the initial state. Write \(P(\sigma,\tau)\) for the ordinary expected signed payoff when defined. Then
\[
 a(s)=\max_{\sigma\ \mathrm{safe}}\inf_{\tau}P(\sigma,\tau),
 \qquad
 b(s)=\min_{\tau\ \mathrm{safe}}\sup_{\sigma}P(\sigma,\tau).
\]
Restricting the inner opponent to safe strategies gives the same two answers. A saddle with well-defined payoffs against **all** unilateral deviations exists at s if and only if \(a(s)=b(s)\). When they agree, the two constructed strategies give such a saddle. Safety is necessary for this interpretation since finite real expectation entails absolute integrability.

The [cap parity theorem](cap-parity.md) now has a strategic interpretation. At an owned state existence of this saddle is equivalent to convergence of the ordinary sequence of common-cap values as the number of further takes grows. Convergence of just the first take prices for all boards and either roller is necessary and sufficient for existence throughout. See [CashParity](../DoubleSix/CashParity.lean). This does not decide that the two prices agree on all standard boards. A full table and a classification of equality at every board remain open.

## Starting in any phase

For a phase represented by a tree t the two prices in player 0's signs are exactly \(T_t(a)\) and \(T_t(b)\). This includes a voluntary roll, a revealed ordered roll, an offer awaiting reply, an accepted cube with a compulsory roll left, every intermediate binary decision and a terminal payment. In the accepted phase prices use units of the **old** cube. The fresh game samples the 30 unequal ordered opening rolls uniformly. The higher roller plays the two numbers immediately. Independent tied openings have been conditioned out, with no automatic doubles. [Opening tree](../DoubleSix/CashOpening.lean).

The same two controllers suffice, initialized in their monitoring modes at the chosen root. The first partial turn is integrated as a finite tree followed by n entire turns. The fallback proof applies because the separation inequalities hold in every allowed starting subtree, including mandatory rolls on both sides of the opening. The [all-phase theorem](../DoubleSix/CashPhases.lean) gives the same equality criterion and proves that global existence is equivalent to convergence of the first take prices above. The [truncation proof](../DoubleSix/CashEntryClip.lean) also gives equivalence of the two opposing classes for any particular safe guarantee.

## Histories and expected payouts

The [state](../DoubleSix/Full.lean) retains both checker lists, the player about to roll and the cube owner. The stake is carried multiplicatively. A legal turn is a finite tree. Its nodes are a signed terminal payment, the next live state, either player's decision, a probability split, or a multiplication by two. Every offer is a choice between a voluntary roll and the opponent's response. That response offers a pass or a take followed by a mandatory roll by the offerer. The accepted cube changes owner. A uniform lottery on the 36 ordered rolls leads to the chooser's tree of legal checker traces. A linear list of alternatives is encoded by testing its elements in order. Its repeated first alternative is harmless. The same list order and a deterministic tie rule can be used throughout. Binary splits do not give a player any additional intervening action.

[Actors](../DoubleSix/CashActor.lean) assign a probability to the next branch where they control the decision. Their memory type is arbitrary. Every observed edge updates both memories. In particular, a list of preceding trees and branch bits records the whole public path from a fixed root. Independent randomized decisions conditional on history are included. The maximizing and minimizing roles in the proof can be reversed by negating every award.

For a pair of actors use finite sums over histories. Define \(A_n\) as the expected absolute payout already realized through n turns, \(Y_n\) the corresponding signed sum and \(p_n\) the expectation of the current stake over live histories. The [probability calculation](../DoubleSix/CashLaw.lean) uses factor one on an accepted double. The [payout calculation](../DoubleSix/CashRun.lean) uses factor two. The [survival proof](../DoubleSix/CashStops.lean) uniformly bounds survival after \(1260j\) turns by \(\rho^j\), \(\rho=1-36^{-1260}<1\). Total probability of a finite payment is one. Since any payment has absolute value at least the current stake and stakes never fall,
\[
      (1-\rho)p_n \le A_{n+1260}-A_n.
\]
Hence bounded \(A_n\) implies \(p_n\to0\). The positive and negative terminal sums then converge, with \(P=\lim Y_n\). These are countable ordinary expectations. There is no truncation convention for an undefined expectation. See [CashTail](../DoubleSix/CashTail.lean) and [CashLimit](../DoubleSix/CashLimit.lean).

## The finite charge construction

Use the designated player's signs throughout this proof. Write F for the Bellman operator in those signs, a for its **least** fixed point and \(T_t(x)\) for the price of a finite decision tree t given continuation x. For player 1 the relevant least fixed point is \(-b\) in the initial notation. The following argument is independent of the number of checker positions.

1. Start at the constant −4. This is a lower barrier, since the designated player can decline to offer, pass every incoming offer, and risk at most three units otherwise. The iterates \(F^n(-4)\) increase to a by continuity, finiteness and minimality. All real solutions lie in \([-3,3]\) by [personal limits](unlimited.md). In particular a is strictly above the starting vector in every coordinate.
2. For a small charge \(d>0\) per live turn use \(G_d(x)=\max(-4,F(x)-d)\) coordinatewise. There exist finite N and positive d with
   \[
        -4<v=G_d^N(-4)\le F^N(-4)\le a,\qquad v+d\le F(v).
   \]
   Moreover, at every decision between subtrees l and r,
   \[
          T_l(a)<T_r(a)\quad\Longrightarrow\quad T_l(a)<T_r(v)
   \]
   and conversely with l and r exchanged. To prove this first choose N large enough at zero charge. All required inequalities are strict and there are finitely many subtrees. Next use continuity of that **finite** iteration in d. Monotonicity from −4 and the strict inequality above the floor at step N give \(v+d\le F(v)\). [Lean proof](../DoubleSix/CashFee.lean).
3. In the initial mode maximize at v. Every such choice is optimal at a. Monitor the opponent's actions. As long as they choose a minimizing branch at a, continue monitoring. At the first strict departure switch permanently to a reserve of N further turns, including the remainder of the current turn as an extra partial turn. In that remainder maximize using \(F^N(-4)\) for the next state. The value of the chosen opponent branch is at least its price at v, which exceeds the original minimum at a. Each following turn with m positive turns left uses \(F^{m-1}(-4)\) as continuation. At zero never offer and always pass. Any fixed legal checker choice suffices from then on. The [controller](../DoubleSix/CashPlan.lean) needs only the initial mode and a counter ranging from 0 through \(N+1\).
4. Promise a in the initial mode and \(F^m(-4)\) with m reserve turns. The conditional expectation of payment or the new promise times the new stake is at least the previous promise times the previous stake, under every opponent choice. This is [CashGain](../DoubleSix/CashGain.lean). It remains essential to control the stake.

## Why the stake is integrable

Let R be the operator with zero terminal charges, no multiplier on a take, and both players maximizing a nonnegative continuation charge. A uniform bound \(R^{1260}1\le\rho\) gives a finite W satisfying
\[
                 1+R(W)\le W.
\]
One construction starts \(u_0=0,\ u_{n+1}=1+R(u_n)\). Subadditivity and positive homogeneity give \(u_{n+1}-u_n\le R^n1\) by induction. Take \(W=u_{1260}/(1-\rho)\). [Proof](../DoubleSix/CashRisk.lean).

In reserve mode at zero use the absolute budget \(H_0=3+3W\), since no accepted double is then possible. Choose \(B_0\ge\max_s H_0(s)\) and \(B_{m+1}=1+2B_m\). Use \(H_m=B_m\) for positive reserve m. These bounds pay for a live turn plus the terminal absolute payment or the next budget times any stake multiplier. [CashFund](../DoubleSix/CashFund.lean).

In the initial mode set
\[
               H(s)=K(a(s)-v(s)),\qquad K=(1+2B_N)/d .
\]
At a current decision subtree t, the charge for the next monitored states is bounded by \(K(T_t(a)-T_t(v))\). At our own decision a maximizer at v suffices. When the opponent stays at a minimum at a, the child's difference is no larger than the parent's. If they leave that minimum, the charge for further monitored states is zero and the reserve budget applies. Probabilities average the bounds, and a take doubles them. Allowing \(2B_N\) additional units covers all reserve transitions and terminal payments in this turn. Thus at the root
\[
 1+\mathbb E[\text{absolute payment or next budget with stake}]
 \le 1+K(F(a)-F(v))+2B_N\le H.
\]
[CashDrift](../DoubleSix/CashDrift.lean) proves this with the full memory update and arbitrary opponent. Iteration bounds \(A_n\) by the initial H. The promise left on live histories has magnitude at most \(4p_n\), which tends to zero. This proves attainment.

## Why the guarantee cannot be improved

For any safe strategy, let its opponent minimize every choice at a. With continuation a the conditional inequality now goes in the opposite direction. Integrability against that particular opponent makes the remainder vanish, so the expected payoff is at most a. [CashOptimal](../DoubleSix/CashOptimal.lean).

This minimizing witness need not itself be safe. Copy it for n complete turns, then always decline to offer and pass any offer. This new opponent is safe against everyone, with an absolute payout bound \(3\cdot2^n\). Against a **fixed** safe player its expected signed payment to that player is at most \(Y_n+3p_n\) computed against the original opponent. Thus a guarantee against every safe opponent is a guarantee against every opponent. No uniform convergence in the opponent's strategy is used. See [CashClip](../DoubleSix/CashClip.lean) and [CashTruncate](../DoubleSix/CashTruncate.lean).

## Reproduction and limits of the result

```sh
lake build DoubleSix.CashLaw DoubleSix.CashPhases DoubleSix.CashEntryClip
```

The proof is existential over finite but enormous sets. For an algorithm use the [rational extrema procedure](extremal.md), then search finite N and positive rational d, checking the strict tests in the displayed construction. A rational d exists by continuity and density. The fallbacks require no new fixed-point computations. The Lean theorem uses real arithmetic and proves existence of witnesses. An extracted or practically feasible full-size solver for these witnesses is still missing. Symmetric caps need not approximate both guarantees by one sequence. The security policies are for a given starting state with memory initialized before play. A finite fallback after an opponent's mistake need not be optimal for the subgame beginning after that mistake.
