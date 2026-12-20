import DoubleSix.StakeInvariant
import DoubleSix.ScorePair
import DoubleSix.StakeNumbers
import DoubleSix.FairRace

/-! Pass the simultaneous inequalities to the cyclic standard game
and pair opposite opening rolls. All numerical examples then hold
without hypotheses on unknown standard-game values. -/
namespace DoubleSix.Stakes
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Boundary
open DoubleSix.Contest DoubleSix.Coordinate DoubleSix.Transport
open Function Filter Topology

variable {k n m s : ℕ} {c d : Capped k} {x y z : ℝ}

theorem limits (hn : 1 < n) (hm : 1 < m) (link : Along s c d x y)
    (p : Plan (wins k n m) (losses k n m) s x y z) :
    Both (value _ (game (stage k n m))) c d x y z := by
  let w := stage k n m
  have steps (i : ℕ) : Invariant n m ((T _ (game w))^[i] (fun _ => -1)) := by
    induction i with
    | zero => exact Stakes.initial n m k
    | succ i ih =>
      rw [iterate_succ_apply']
      exact ih.step hn hm
  intro b t
  have sequence := Stochastic.block_converges (contraction _ (game w)) (fun _ => -1)
  have a := tendsto_pi_nhds.mp sequence (b,t,c)
  have r := tendsto_pi_nhds.mp sequence (b,!t,d)
  have l1 := ((a.const_mul probability.a).add_const probability.b).const_mul x
  have l2 := ((r.const_mul probability.a).add_const probability.b).const_mul y
  apply le_of_tendsto (l1.add l2)
  apply Eventually.of_forall
  intro i
  simpa only [iterate_mul,Units.eval] using (steps (1260*i)).live link p b t

theorem game_bound (hn : 1 < n) (hm : 1 < m) {H : ℝ}
    (plan : Plan (wins k n m) (losses k n m) 1 1 1 (2*H)) :
    F k n m ≤ H := by
  let w := stage k n m
  have lim := limits hn hm (Along.center 1) plan
  have each (d : Roll) (hd : d ∈ Cube.opening) :
      1*probability.eval (Full.first w d) + 1*probability.eval (Full.first w d.swap) ≤ 2*H := by
    have ne := Exchange.distinct d hd
    have e : decide (d.swap.1 < d.swap.2) = !decide (d.1 < d.2) := by
      change decide (d.2 < d.1) = !decide (d.1 < d.2)
      by_cases lt : d.1 < d.2
      · simp [lt,not_lt.mpr lt.le]
      · simp [lt,show d.2 < d.1 by omega]
    unfold Full.first
    rw [e]
    exact plan.here.choose hn hm rfl rfl lim Full.initial
      (decide (d.1 < d.2)) d d.swap (swap_roll Full.initial.val d.1 d.2)
  have pair := average Cube.opening (Full.first w) (Full.first w ∘ Prod.swap)
    Cube.opening_mass.2.1 (by decide) each
  have same := (Exchange.opening_swap.map (Full.first w)).sum_eq
  rw [List.map_map] at same
  rw [same,Nat.cast_ofNat] at pair
  change 1*probability.eval (openingValue (stage k n m)) +
    1*probability.eval (openingValue (stage k n m)) ≤ 2*H at pair
  rw [price k (by omega : 0 < n) (by omega : 0 < m)] at pair
  linarith only [pair]

theorem standard (hk : 0 < k) : Principle (F k) := by
  constructor
  · intro n hn
    simp [F,hn.ne']
  · intro n m
    by_cases a : n=0
    · simp [F,a]
    linarith only [flip_zero k (show 0 < n by omega) m,(baseline hk m n).1]
  · intro n hn
    exact (crawford_le hk hn).trans (one_game hk n)
  intro n m hn hm H plan
  exact game_bound hn hm plan

theorem exponential_match {U V : ℕ} (hv : 0 < V) (h : (1:ℝ) < U/(V:ℝ))
    (root : 1 < ((U:ℝ)/V - 1/2)*((U:ℝ)/V)) :
    ∃ q : ℝ, 1 < q ∧ ∀ k : ℕ, 0 < k → ∀ n m, F k n m * q^(V*n) ≤ q^(U*(m-1)) := by
  obtain ⟨q,hq⟩ := possibility hv h root
  exact ⟨q,hq.1,fun _ hk => hq.gap hv (standard hk)⟩

theorem certified_rates (hk : 0 < k) {a b : ℕ} (i : (a,b) ∈ Digits.catalog) (n m : ℕ) :
    F k n m * Digits.den a b n m ≤ Digits.num a b n m :=
  Digits.integer (Digits.all_rates i) (standard hk) n m

theorem examples (hk : 0 < k) :
    F k 1000 500 * 100000 < 849 ∧ F k 2000 1000 * 10000000 < 761 ∧
    F k 15000 10000 * 10000 < 47 :=
  ⟨Digits.thousand (standard hk),Digits.twice (standard hk),Digits.long (standard hk)⟩

theorem geometric {U V : ℕ} (hv : 0 < V) (h : Split.Above (U/(V:ℝ))) :
    ∃ q : ℝ, 1 < q ∧ ∀ k : ℕ, 0 < k → ∀ n m, F k n m * q^(V*n) ≤ q^(U*(m-1)) := by
  obtain ⟨q,hq⟩ := Split.advanced hv h
  exact ⟨q,hq.1,fun _ hk => hq.gap hv (standard hk)⟩

theorem geometric_1098 :
    ∃ q : ℝ, 1 < q ∧ ∀ k : ℕ, 0 < k → ∀ n m, F k n m * q^(500*n) ≤ q^(549*(m-1)) :=
  geometric (by decide) (Or.inr (by norm_num [Split.disc]))

theorem certified_split (hk : 0 < k) {a b : ℕ} (i : (a,b) ∈ Limb.catalog) (n m : ℕ) :
    F k n m * Digits.den a b n m ≤ Digits.num a b n m :=
  Digits.integer (Limb.all_rates i) (standard hk) n m

theorem extra_examples (hk : 0 < k) :
    F k 13000 10000 * 1000 < 184 ∧ F k 14000 10000 * 100000 < 398 ∧
    F k 15000 10000 * 1000000000 < 1229 :=
  ⟨close_race (standard hk),mid_race (standard hk),far_race (standard hk)⟩

#print axioms geometric
#print axioms geometric_1098
#print axioms certified_split
#print axioms extra_examples
#print axioms exponential_match
#print axioms certified_rates
#print axioms examples
end DoubleSix.Stakes
