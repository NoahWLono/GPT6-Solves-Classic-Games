# Exact recovery from charged sweeps

The [new Lean algorithm](../DoubleSix/CashEngine.lean) takes just a finite state list, the rational game program and a designated player. In particular, it requires no enumeration of rational price vectors or candidate policies. It applies to the full standard unlimited cube under [the stated safety convention](attainment.md), with either ordinary or Jacoby scoring. The proof is finite and exact. The dense reference code cannot enumerate a full-size board.

## Algorithm

Use the designated player's signs. The price sought is the least fixed point a of the resulting turn operator F. The other bound comes from reversing the signs and taking that player's least point. Let \(v_0=-4\), and repeat the following at stage n.

1. Make all choices in all turn trees deterministic by evaluating their descendant prices at \(v_n\). The designated player takes the maximum, the other the minimum. Break ties to the left. Call this deterministic policy's operator T.
2. Try solving \(T(x)=x\) by the finite elimination below. Keep the result y as a proposal only. The reference implementation uses Lean's total rational division even if a trial pivot is zero.
3. Test \(F(y)=y,\ |y|\le3,\ v_n>-4\). At **every** decision with subtrees L and R check both implications
\[
L(y)<R(y)\Rightarrow L(y)<R(v_n),\qquad
R(y)<L(y)\Rightarrow R(y)<L(v_n).
\]
Here L and R denote optimal subtree prices with the argument used as continuation. The tests use the full unfrozen game. If all succeed, return y and the guard with counter n.
4. Otherwise advance \(v_{n+1}=\max(-4,F(v_n)-2^{-n})\) and repeat.

The solution controller continues to monitor and can [change its strategy after a deviation](attainment.md). Playing the two frozen policies forever has no general safe-payoff guarantee.

## Why it stops

The [single-pass lemma](sweep.md) proves that for all sufficiently large n the tests with y=a hold, with
\[
         v_n+2^{-n}\le F(v_n)\le a.
\]
Every choice at \(v_n\) then attains the corresponding optimum at a too. For example if the left side is better at a and strictly so, its price at \(v_n\) exceeds the right side's price at a, hence also the right side's price at \(v_n\). A tie at a needs no separation. Use this argument recursively, including at minimizing gates. Thus \(T(a)=a,\ T(v_n)=F(v_n)>v_n\). T is monotone and affine in the continuation. [Proof for the frozen tree](../DoubleSix/CashFreeze.lean).

Here is the key linear fact. Suppose T is monotone and affine and
\[
                      v\le a,\qquad v<T(v),\qquad T(a)=a.
\]
Fix **any** coordinate k. Let \(c=T(e_k)-T(0)\ge0\). Replacing \(v_k\) by \(a_k\) in v gives a vector below a. Consequently
\[
        T(v)_k+(a_k-v_k)c_k\le a_k,\qquad a_k>v_k,\qquad 1-c_k>0.
\]
Form the new operator
\[
           E(x)=T(x)+c\frac{T(x)_k-x_k}{1-c_k}.
\]
This evaluates T after replacing \(x_k\) by \(T(x[k:=0])_k/(1-c_k)\). Thus E is monotone, affine, independent of k and preserves any earlier eliminated independences. Every fixed point of T remains fixed. Also \(E(v)\ge T(v)>v\), so the same argument applies at the next step. After all keys the operator is constant, and evaluating at zero returns the only possible fixed point. [Positive pivots](../DoubleSix/CashPivot.lean) · [elimination proof](../DoubleSix/CashEliminate.lean).

This argument requires no limiting policy, no stable choice among ties and no uniqueness of the original nonlinear equations. Every sufficiently late trial returns a. The [early success proof](../DoubleSix/CashTarget.lean) handles any earlier acceptance, including after a degenerate linear solve. A passing vector y is fixed, bounds all ordinary iterates from −4 from above and with its charged guard gives a safe strategy guaranteeing y. The greatest possible safe guarantee is a. Minimality gives the reverse inequality. Hence y=a.

## Representation and cost

Maintain only the D+1 samples at zero and each unit vector for D state keys. The formula for E updates each sample from the corresponding old one, the zero column and the column at k. [The rational implementation](../DoubleSix/CashSamples.lean) preserves every sample in Lean. Dense elimination uses \(O(D^2)\) stored rationals and \(O(D^3)\) rational operations per trial, in addition to constructing the samples and checking the trees. The list-based reference implementation can also spend \(O(D^4)\) key comparisons. With L instructions and maximum depth h, direct evaluation at D+1 inputs with decisions frozen in advance takes \(O(DL)\) arithmetic operations. Recomputing descendant prices for each comparison can add a factor h. These costs exclude coefficient growth. The number of sweeps is proved finite without a practical upper bound.

Even after merging permutations, the [placement count](complexity.md) exceeds \(1.85\times10^{19}\) before adding cube rights and named players. A dense square would require more than \(3.4\times10^{38}\) numbers even at that lower count. The reference [full-board theorem](../DoubleSix/CashWhole.lean) uses explicit checker lists. Sparse or blockwise elimination, early certification, and much stronger reductions are needed for large calculations.

## Execution

```sh
lake build DoubleSix.CashEngineDemo DoubleSix.CashWhole
```

The [four-state execution](../benchmarks/pivot-lean.txt) supplies the game from [the example](sweep.md#a-four-state-execution-with-no-saddle). The only runtime inputs are rules and player label. At n=19 both solves recover the exact asymmetric vectors and the reserve trigger. The [identity theorem](../DoubleSix/CashEngineDemo.lean) proves equality with the independently derived prices for each label. The printed sweep count is runtime evidence. `Pivot.Whole` exports `compute`, `value`, `quote`, `choose`, `update` and `agree`. Its semantics are the [same price and action interface](cash-code.md) with the new search and possible different tie choices.

## Canonical keys with the same ordered choices

[Sorting the two lists](../DoubleSix/Canonical.lean) removes permutations of the checkers. [CashOrder](../DoubleSix/CashOrder.lean) proves the stronger fact needed by the watcher. Every legal trace has the same position in the filtered list after sorting. Its endpoint differs only by permutation. This works because the move generator walks source numbers, not indices into the unsorted lists.

Let e encode the sorted representative and d include a representative back into the full domain. The [tree identity](../DoubleSix/CashSorted.lean) is
\[
       e(d(x))=x,\qquad \mathrm{mapNext}(e,G(s))=H(e(s)).
\]
It retains every ordered roll, payment, decision bit, subtree and multiplier. In particular the [finite probability and price iterates](../DoubleSix/CashMap.lean) agree. Taking increasing limits from the strict lower barrier gives the same least fixed point on each set of equivalent states. Conversely a fixed point in the smaller game lifts to a fixed point in the original. A guard also lifts with the initial mode and reserve counter unchanged. The [memory correspondence](../DoubleSix/CashLift.lean) includes the response to **any** opposing choice.

The [canonical solver](../DoubleSix/CashKeys.lean) operates on sorted keys and can be called on ordinary unsorted roots. Its `actions` and `optimal` are theorems in the **original** game. The proof includes equality of exact prices to the larger procedure. The two controllers may select different guards. Six contexts per checker placement remain in this reference program, since it handles both named rollers and the three rights.
