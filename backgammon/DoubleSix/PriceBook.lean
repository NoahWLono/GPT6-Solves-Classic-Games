import DoubleSix.OpenRace

/-! Separation of owned and centered rights. A bound on a discarded
offer is enough if rolling in both center games meets that bound. -/
namespace DoubleSix.PriceBook
open DoubleSix.Unlimited DoubleSix.Full DoubleSix.Arena DoubleSix.Executable
open DoubleSix.Rules.Race DoubleSix.OpenRace
open Function Filter Topology

theorem roll_invariant (j k : Bool) (x y : Node → ℝ)
    (agree : ∀ s : Node, s.2.2 ≠ none → x s = y s)
    (s : Node) (owned : s.2.2 ≠ none) : R j x s = R k y s := by
  rcases s with ⟨b,t,c⟩
  change c ≠ none at owned
  have win (l : Rules.Side) :
      (terms (unitRoll j)).win t c l = 1*(terms (unitRoll k)).win t c l := by
    simp [terms,unitRoll,Cube.factor,owned]
  have eq := Transport.scaled (terms (unitRoll j)) (terms (unitRoll k)) x y b t c c
    (by norm_num : (0:ℝ) ≤ 1) win
    (fun a i => (agree (a,i,c) owned).trans (one_mul _).symm)
  rw [one_mul] at eq
  exact eq

theorem owned_iterates (j k : Bool) (u : Node → ℝ) (n : ℕ) (s : Node)
    (owned : s.2.2 ≠ none) : (F j)^[n] u s = (F k)^[n] u s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    have h := roll_invariant j k _ _ ih
    have one (x y : Node → ℝ)
        (v : ∀ t : Node, t.2.2 ≠ none → R j x t = R k y t) : F j x s = F k y s := by
      unfold F
      rw [v s owned,v (afterTake s) (by simp [afterTake])]
    exact one _ _ h

/-- This identity holds on owned rights even in contact. It identifies
corresponding limits and does not require the two limits to coincide. -/
theorem owned_limits (j k : Bool) (u : Node → ℝ) {a b : Node → ℝ}
    (ha : Tendsto (fun n : ℕ => (F j)^[n] u) atTop (𝓝 a))
    (hb : Tendsto (fun n : ℕ => (F k)^[n] u) atTop (𝓝 b))
    (s : Node) (owned : s.2.2 ≠ none) : a s = b s := by
  apply tendsto_nhds_unique (tendsto_pi_nhds.mp ha s)
  exact (tendsto_pi_nhds.mp hb s).congr
    (fun n => owned_iterates k j u n s owned)

theorem shared (j k : Bool) {x y : Node → ℝ} (hx : F j x = x) (hy : F k y = y)
    (s : Node) (a : apart s.1.val) (owned : s.2.2 ≠ none) : x s = y s := by
  have g := owned_iterates j k x (horizon s.1.val) s owned
  rw [iterate_fixed hx,forget k _ y s a _ le_rfl,iterate_fixed hy] at g
  exact g

noncomputable def price (t : Bool) (u : ℝ) : ℝ := 2 + (if t then -u else u)
noncomputable def boundary (v : ℝ) := min 3 (2*v-2)

theorem fixed_after_take (j : Bool) {x : Node → ℝ} (hx : F j x = x) (s : Node) :
    R j x (afterTake s) = x (afterTake s) := by
  have h := congrFun hx (afterTake s)
  have no : ¬mayOffer (afterTake s) := by cases t : s.2.1 <;> simp [afterTake,mayOffer,t]
  rw [F,if_neg no] at h
  exact h

theorem balance (j : Bool) {x : Node → ℝ} (hx : F j x = x) (s : Node)
    (can : mayOffer s) :
    price s.2.1 (x s) = max (price s.2.1 (R j x s))
      (boundary (price s.2.1 (x (afterTake s)))) := by
  have h := congrFun hx s
  rw [F,if_pos can,fixed_after_take j hx] at h
  rw [← h]
  cases t : s.2.1 <;> simp only [price,boundary,t,Bool.false_eq_true,if_true,if_false]
  all_goals
    simp only [max_def,min_def]
    split_ifs <;> linarith

/-- Discarding the offer at one center by comparison. This only needs
an upper bound. In particular it also covers the clipped price zero. -/
theorem omit_price (j k : Bool) {x y : Node → ℝ} (hx : F j x = x) (hy : F k y = y)
    (s : Node) (a : apart s.1.val) (can : mayOffer s)
    (q : ℝ) (bound : boundary (price s.2.1 (x (afterTake s))) ≤ q)
    (roll : q ≤ price s.2.1 (R k y s)) : y s = R k y s := by
  have eq := balance k hy s can
  have h := shared j k hx hy (afterTake s) a (by simp [afterTake])
  rw [← h,max_eq_left (bound.trans roll)] at eq
  cases t : s.2.1 <;> simpa [price,t] using eq

#print axioms owned_limits
#print axioms shared
#print axioms balance
#print axioms omit_price
end DoubleSix.PriceBook
