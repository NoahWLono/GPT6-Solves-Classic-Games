import DoubleSix.ToyCredit

/-! The two deterministic turns and the possible intervening offers. -/
namespace DoubleSix.Toy
open DoubleSix.Stakes.Split Seat
noncomputable section

variable {r e : ℝ} {N n m s : ℕ} {P : Award} {X : Grid}

theorem Game.start (g : Game r N n m) (q : Seat) : S r q ≤ 1 := by
  cases q <;> simp only [S] <;> linarith only [g.toLow.prices.1,g.toLow.prices.2.2]

theorem Supports.delayD (u : Supports r N n m (S r) X e) (free : Bool) (g : Game r N n m) :
    Supports r N n m (D r) (delay m free X) e := by
  apply u.swap.response free g
  intro q b
  cases q <;> simp only [canB,Seat.flip,S] at * <;> first
    | contradiction
    | linarith only [g.toLow.prices.1,g.toLow.prices.2.1]

theorem t_prices {r : ℝ} (h : Low r) (q : Seat) (b : q.canB) :
    T r q ≤ 2*T r ba := by
  cases q <;> simp only [canB,T] at * <;> first
    | contradiction
    | linarith only [h.prices.1,h.prices.2.1]

theorem s_prices (r : ℝ) (q : Seat) (b : q.canB) :
    T r q.flip ≤ 2*T r ba.flip := by
  cases q <;> simp only [canB,Seat.flip,T] at * <;> first | contradiction | linarith

theorem send_price (r : ℝ) (q : Seat) (b : ¬q.canA) :
    S r q = T r q.flip := by
  cases q <;> first | rfl | contradiction

theorem send_self (r : ℝ) (q : Seat) (b : q.canA) :
    S r q = alpha r := by
  cases q <;> first | rfl | contradiction

theorem Supports.start (u : Supports r N n m (T r) X e) (free : Bool)
    (g : Game r N n m) (pay : Prizes r N n m P e) :
    Supports r N n m (S r) (send n m free P X) e := by
  have stay := u.swap.response free g (s_prices r)
  constructor
  · intro s v q
    rw [send]
    split
    · rename_i yes
      exact min_credit (pay.floor false s v.1 v.regular)
        (u.floor _ (v.double (yes.2.1.le.trans g.ncap)) bb)
    exact stay.floor s v q
  · intro s v ns q
    rw [send,if_neg (fun yes => (not_lt_of_ge ns) yes.2.1)]
    exact stay.goal s v ns q
  intro s v q
  rw [send]
  split
  · rename_i yes
    rw [send_self r q yes.1]
    apply min_credit
    · exact (add_le_add le_rfl (mul_le_of_le_one_right (Nat.cast_nonneg s)
        g.toLow.prices.2.2)).trans (pay.win s v.1 v.regular)
    have take := u.line _ (v.double (yes.2.1.le.trans g.ncap)) bb
    simp only [T,Nat.cast_mul,Nat.cast_ofNat] at take
    linarith only [take]
  rename_i no
  by_cases b : q.canA
  · rw [send_self r q b]
    rcases lt_or_ge s n with lo|hi
    · have final : ¬1<m := fun good => no ⟨b,lo,good⟩
      exact (g.last v final lo).trans (stay.floor _ v q)
    exact (g.over v g.toLow.prices.2.2).trans (stay.goal s v hi q)
  rw [send_price r q b]
  exact stay.line s v q

#print axioms Supports.start
end
end DoubleSix.Toy
