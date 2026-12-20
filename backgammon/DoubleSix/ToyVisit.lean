import DoubleSix.ToyLottery

/-! The four lottery comparisons and the three-stage induction. -/
namespace DoubleSix.Toy
open DoubleSix.Stakes.Split Seat
noncomputable section

variable {r e x : ℝ} {N n m s : ℕ} {P : Award} {X : Grid}

theorem reply {q : Seat} (b : q.roller) (g : Low r) :
    T r q = alpha r/2 ∧ -beta r ≤ D r q.flip := by
  cases q <;> simp only [roller,T,D,S,Seat.flip] at * <;> first
    | contradiction
    | exact ⟨trivial,by linarith only [g.prices.1]⟩

theorem play_safe {q : Seat} (b : ¬q.roller) (na : q ≠ aa) :
    T r q = -beta r := by
  cases q <;> first | rfl | contradiction

theorem choose_line (g : Game r N n m) (z : 0 ≤ x) (pay : Prizes r N n m P e)
    (after : Supports r N n m (D r) X (e+x)) (hs : Valid N s) (q : Seat) :
    h r n m + s*T r q ≤ choose r n P X s q + cost e x := by
  have d := odds g.toLow
  have win := pay.win s hs.1 hs.regular
  have loss := pay.loss s hs.1 hs.regular
  have next := after.line _ hs q.flip
  have sp := (Nat.cast_nonneg s : (0:ℝ) ≤ s)
  by_cases roll : q.roller
  · obtain ⟨eq,more⟩ := reply roll g.toLow
    rw [choose,if_pos roll,eq]
    apply min_credit
    · refine le_trans ?_ (mix_le d.simple d.p_le z loss (mix_lift z win))
      rw [← d.second,mix]
      exact le_of_eq (by ring)
    have m1 : h r n m + s*(-beta r) ≤ X s q.flip + (e+x) :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left more sp)).trans next
    refine le_trans ?_ (mix_le d.triple d.stop z
      (pay.win _ hs.triple.1 hs.triple.2) m1)
    rw [← d.safe,mix]
    push_cast
    exact le_of_eq (by ring)
  by_cases a : q=aa
  · subst q
    by_cases small : s<n
    · rw [choose,if_neg roll,if_pos (And.intro rfl small)]
      have m1 : h r n m + s*alpha r ≤ X s ba + (e+x) := next
      refine le_trans ?_ (mix_le d.triple d.stop z
        (pay.loss _ hs.triple.1 hs.triple.2) m1)
      rw [mix,T]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left d.risk sp]
    exact (g.over hs (show T r aa ≤ 1 by rw [T]; linarith only [g.toLow.prices.1])).trans
      (choose_goal g z pay after hs (le_of_not_gt small) aa)
  rw [choose,if_neg roll,if_neg (fun t => a t.1),play_safe roll a]
  refine le_trans ?_ (mix_le d.simple d.p_le z win (mix_lift z loss))
  rw [← d.first,mix]
  exact le_of_eq (by ring)

theorem Prizes.weaken (a : Prizes r N n m P e) (z : 0 ≤ x) :
    Prizes r N n m P (cost e x) := by
  have hi (p j) : P p j + e ≤ P p j + cost e x := by unfold cost; linarith only [z]
  exact ⟨fun b j l k => (a.floor b j l k).trans (hi b j),
    fun j l k q => (a.goal j l k q).trans (hi false j),
    fun j l k => (a.win j l k).trans (hi false j),
    fun j l k => (a.loss j l k).trans (hi true j)⟩

theorem one_round (g : Game r N n m) (z : 0 ≤ x) (pay : Prizes r N n m P e)
    (after : Supports r N n m (D r) X (e+x)) (free : Bool) :
    Supports r N n m (S r) (visit r n m free P X) (cost e x) := by
  have lottery : Supports r N n m (T r) (choose r n P X) (cost e x) :=
    ⟨fun _ v => choose_floor g z pay after v,
     fun _ v ns => choose_goal g z pay after v ns,fun _ v => choose_line g z pay after v⟩
  exact (lottery.response free g (fun _ yes => t_prices g.toLow _ yes)).start free g
    (pay.weaken z)

#print axioms one_round
end
end DoubleSix.Toy
