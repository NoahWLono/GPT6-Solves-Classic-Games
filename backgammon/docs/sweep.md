# A single pass for the guard and a uniform error bound

The [rational procedure](cash-code.md) searched two natural numbers after obtaining a candidate price vector. The [single-pass theorem](../DoubleSix/CashSweep.lean) needs just one sequence. Use the signs of the player seeking a safe guarantee and let \(a\) be the least fixed point of that signed operator F.

## Finding a safe controller

Set \(x_0=-4\), \(d_n=2^{-n}\) and
\[
      x_{n+1}=\max(-4,F(x_n)-d_n).
\]
At stage n test \(x_n>-4\) and every [separation inequality](attainment.md) with \(v=x_n\). Stop at success, with \(N=n\). The following facts justify the procedure.

* The sequence increases by monotonicity of F and decrease of \(d_n\). It stays below \(F^n(-4)\le a\).
* Fix any successful constant charge \(1/(k+1)\) and its number p of iterations from the earlier construction. At stage k the sequence is at least −4 and the charge is at most \(1/(k+1)\). Thus by stage k+p the new vector dominates that successful vector. All tests persist under an increase in v, since each continuation price is nondecreasing.
* At success, \(v+d_N\le F(v)\) by monotonicity of the sequence and strict separation from the floor. This uses the charge on the **next** update.

The [tabulated loop](../DoubleSix/CashTab.lean) is total for the sound finite jobs described there. It stores explicit rows at each step. The initial function-valued attempt led to costly repeated evaluation on even the four-state example. Replacing a table by the stored rows preserves all coordinates on the covered domain. The loop needs N sweeps plus N+1 tests. The reference list representation uses linear lookup in the number of keys. The current strict tests may reevaluate child expressions at each ancestor. A reserve decision with m turns left can reconstruct its ordinary table in m−1 sweeps. [Controller proof](../DoubleSix/CashLinear.lean) · [standard application](../DoubleSix/CashRapid.lean).

## Bounding the unpaid stake and signed error

Against any opponent and memory, let H be the budget from [attainment](attainment.md). Its [one-step inequality](../DoubleSix/CashDrift.lean) pays for a live turn plus the terminal award or the new budget times the new stake. It implies \(H\ge1\). Every reachable counter lies between zero and \(N+1\), besides the initial monitoring mode. An upper bound for H on those modes is
\[
 B_0=3+3(1260)36^{1260},\qquad
 M=((B_0+1)2^{N+1}-1)\max(1,7/d_N).
\]
Indeed the expected waiting cost before absorption is bounded by a sum of blocks of 1,260 turns with survival ratio \(1-36^{-1260}\). The reserve recurrence is \(B_{n+1}=1+2B_n\), and in monitoring mode the price difference is at most seven. See [explicit funds](../DoubleSix/CashBlock.lean).

Write \(\rho=1-1/M\). Ignoring the terminal payment, the expected next budget times stake is at most \(H-1\le\rho H\) per current unit. [Induction within the reachable modes](../DoubleSix/CashHorizon.lean) bounds the expected remaining budget by \(\rho^n H\) after n turns. This bounds both the expected live stake and every additional absolute payout tail. For signed payouts use the same bound with each sign and take limits. [Whole-turn proof](../DoubleSix/CashExponential.lean).

Starting in any legal phase, play that first tree then n complete turns. The first tree can at most double the stake. The [partial-turn calculation](../DoubleSix/CashPartial.lean) gives
\[
       |\mathbb E P - Y_n|\le 2M\rho^n ,
\]
where \(Y_n\) is the signed sum of payments already made. This is uniform in all opposing strategies, with no restrictions on their memory or safety. The same error controls the difference of the two infima against a fixed certified controller. `Rapid.uniform` and `Rapid.decays` give a rational computable right-hand side tending to zero. Its constants are deliberately crude. This bound is for these controllers from a legal starting memory. An unrestricted pair may have undefined expectation.

## A four-state execution with no saddle

In the [alternating example](unlimited.md#why-a-uniqueness-test-matters) a roll wins a single unit with probability 1/4. Otherwise the other player rolls. Keep the standard offer, pass, take and redouble protocol. The player on turn either owns the cube or faces the other owner's cube. In the designated player's signs the least price vector, ordered by this player rolling without then with ownership followed by the opponent rolling without then with ownership, is
\[
       (1/28,1/7,-1/7,-2/7).
\]
The other player's vector uses the same entries with rollers exchanged. [Lean proof of extremality](../DoubleSix/CashQuarter.lean) · [security and strict gap](../DoubleSix/CashQuarterResult.lean). No state has a saddle defined against all unilateral deviations. This example does not embed a backgammon board.

The [Lean run](../benchmarks/quarter-lean.txt) and [independent fractions](../benchmarks/quarter.txt) both report N=19 with matching tables. Initially roll with ownership, take an incoming double, and switch after a costly opposing roll without doubling. This allocates 20 slots including that partial turn. Pass in the zero reserve mode. The numerical traces are execution checks. Kernel proofs cover security and nonexistence of a saddle independently of the printed stopping index.

```sh
lake build DoubleSix.CashRapid DoubleSix.CashQuarterResult
python3 scripts/quarter.py
```
