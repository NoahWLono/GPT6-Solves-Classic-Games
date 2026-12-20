import DoubleSix.ShiftMatch

/-! Positive exponent caps. If the first cap covers the opponent's
distance and the second cap covers ours, moving to the second can only
increase our opening price. In particular all sufficient caps agree. -/
namespace DoubleSix.Contest
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules
open DoubleSix.Coordinate DoubleSix.Boundary

variable {k l n m : ℕ}

theorem crawford_cap (hk : 0 < k) (hl : 0 < l) (hn : 0 < n) :
    F k n 1 ≤ F l n 1 := by
  let R := fun (c : Capped k) (d : Capped l) => c = none ∧ d = none
  have h : Twin (stage k n 1) (stage l n 1) R probability probability := by
    constructor
    · constructor
      · exact fun _ => ⟨rfl,rfl⟩
      · rintro c d ⟨rfl,rfl⟩ p side
        change probability.eval (settle (fresh k) (score n false) p (points none side)) ≤
          probability.eval (settle (fresh l) (score n false) p (points none side))
        rw [award _ _ _ _ (pts none side).1,award _ _ _ _ (pts none side).1,independent hk hl]
      rintro c d ⟨rfl,_⟩ opt
      change (stage k n 1).canOffer false none = true at opt
      rw [disabled] at opt
      contradiction
    rintro c d ⟨_,rfl⟩ opt
    rw [disabled] at opt
    contradiction
  have g := h.opening (i:=0) (j:=0) le_rfl ⟨rfl,rfl⟩
  rwa [price k hn Nat.one_pos,price l hn Nat.one_pos] at g

theorem cap_order (hk : 0 < k) (hl : 0 < l) (roomA : n ≤ 2^l) (roomB : m ≤ 2^k) :
    F k n m ≤ F l n m := by
  suffices h : ∀ z i j : ℕ, i+j < z → i ≤ 2^l → j ≤ 2^k → F k i j ≤ F l i j from
    h (n+m+1) n m (by omega) roomA roomB
  intro z
  induction z with
  | zero => intro i j le; omega
  | succ z prev =>
    intro i j len ri rj
    by_cases x : i=0
    · simp [F,x]
    by_cases y : j=0
    · simp [F,y,x]
    have ip : 0 < i := Nat.pos_of_ne_zero x
    have jp : 0 < j := Nat.pos_of_ne_zero y
    by_cases a : j=1
    · subst j
      exact crawford_cap hk hl ip
    by_cases b : i=1
    · subst i
      linarith only [flip k Nat.one_pos jp,flip l Nat.one_pos jp,crawford_cap hl hk jp]
    rw [← one_mul (F k i j)]
    apply Shift.applies
    refine ⟨hl,by omega,by omega,le_rfl,le_rfl,Or.inr ri,Or.inr rj,zero_le_one,?_,?_⟩
    · intro p hp
      rw [one_mul]
      exact prev _ _ (by omega) (by omega) rj
    intro p hp
    rw [one_mul]
    exact prev _ _ (by omega) ri (by omega)

theorem caps (hk : 0 < k) (hl : 0 < l)
    (nk : n ≤ 2^k) (mk : m ≤ 2^k) (nl : n ≤ 2^l) (ml : m ≤ 2^l) :
    F k n m = F l n m := le_antisymm (cap_order hk hl nl mk) (cap_order hl hk nk ml)

noncomputable def standard (n m : ℕ) := F (n+m+1) n m

theorem sufficient (hk : 0 < k) (nk : n ≤ 2^k) (mk : m ≤ 2^k) :
    standard n m = F k n m := by
  have e : n+m+1 ≤ 2^(n+m+1) := Nat.lt_two_pow_self.le
  exact caps (Nat.succ_pos _) hk (by omega) (by omega) nk mk

theorem usual_order {n' m' : ℕ} (hn : n ≤ n') (hm : m' ≤ m)
    (h : 0 < m') : standard n' m' ≤ standard n m := by
  have q := Nat.succ_pos (n'+m)
  have e : n'+m+1 ≤ 2^(n'+m+1) := Nat.lt_two_pow_self.le
  rw [sufficient q (by omega) (by omega),sufficient (n:=n) (m:=m) q (by omega) (by omega)]
  by_cases z : n=0
  · subst n
    exact (lower q h (Nat.zero_le n')).trans (by simp [F])
  exact (lower q h hn).trans (higher q (Nat.pos_of_ne_zero z) hm)

#print axioms cap_order
#print axioms sufficient
#print axioms usual_order
end DoubleSix.Contest
