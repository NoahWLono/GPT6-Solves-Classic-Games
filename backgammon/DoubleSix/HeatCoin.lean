import DoubleSix.HeatPrice

/-! A score barrier independent of which offers are live. The adverse
side may decline to double and take all offers. The resulting symmetric
single-win contest has exact opening price zero. -/
namespace DoubleSix.Heat
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Tilt DoubleSix.Contest
open DoubleSix.Coordinate DoubleSix.Boundary DoubleSix.Cell
open DoubleSix.Exponential (amount_le)
noncomputable section

def single := layer 0 false (fun _ _ => false) (fun p _ => sign p)

theorem single_fair : openingValue single = 0 := by
  have e : openingValue single = -openingValue single :=
    Exchange.fresh_dual (Exchange.layers 0 false (fun _ _ => rfl)
      (fun p _ => by cases p <;> norm_num [sign]))
  linarith

variable {k n m : ℕ} {a b : ℝ}

theorem coin (s : Cube.Score) (ab : b ≤ a) (bb : 0 ≤ b)
    (h : ∀ p j, 0 < j → j ≤ D k →
      probability.eval (settle (fresh k) s p j) ≤ if p then b else a) :
    probability.eval (fresh k s) ≤ (a+b)/2 := by
  let u : Units := ⟨(a-b)/2,(a+b)/2,by linarith⟩
  have e (p) (j : ℕ) (hj : 0 < j) (lj : j ≤ D k) :
      probability.eval (settle (fresh k) s p j) ≤ u.eval (sign p) := by
    apply (h p j hj lj).trans
    cases p <;> simp [u,sign,Units.eval] <;> linarith
  let r := matchLayer k s (settle (fresh k) s)
  have rel : Twin r single (fun _ _ => True) probability u := by
    constructor
    · constructor
      · exact fun _ => ⟨rfl,rfl⟩
      · intro c d _ p l
        change probability.eval (settle (fresh k) s p (Cube.stake (decode c) *
          Cube.factor l false (decode c))) ≤ u.eval (sign p)
        rw [award_points]
        exact e p _ (payout c l (amount_le c)).1 (payout c l (amount_le c)).2
      exact fun _ _ => Or.inl trivial
    intro c d _ yes
    simp [single,layer] at yes
  have org : probability.eval (-1) ≤ u.eval 0 := by
    rw [chance]
    simp [u,Units.eval]
    linarith
  have t := rel.opening org trivial
  change probability.eval (openingOp k (fresh k) s) ≤ _ at t
  rw [score_equation,single_fair] at t
  simpa only [u,Units.eval,mul_zero,zero_add] using t

def Barrier (k : ℕ) (B : ℕ → ℕ → ℝ) : Prop :=
  (∀ m, 1 ≤ B 0 m) ∧ ∀ n m, ∃ a b : ℝ, b ≤ a ∧ 0 ≤ b ∧ (a+b)/2 ≤ B n m ∧
    (∀ j, 0 < j → j ≤ D k → B (n-j) m ≤ a) ∧
    (∀ j, 0 < j → j < m → B n (m-j) ≤ b)

theorem Barrier.price {B} (g : Barrier k B) (s : Cube.Score) :
    probability.eval (fresh k s) ≤ B (s.away false) (s.away true) := by
  suffices aux : ∀ t : ℕ, ∀ s : Cube.Score, Cube.remaining s < t →
      probability.eval (fresh k s) ≤ B (s.away false) (s.away true) from
    aux _ s (Nat.lt_succ_self _)
  intro t
  induction t with
  | zero => intros; omega
  | succ t ih =>
    intro s hs
    obtain ⟨a,b,ab,bb,val,win,loss⟩ := g.2 (s.away false) (s.away true)
    refine le_trans (coin s ab bb ?_) val
    intro p j hj lj
    rw [settle,if_neg hj.ne']
    by_cases stop : s.away p ≤ j
    · rw [if_pos stop,chance]
      cases p
      · have v := win j hj lj
        rw [Nat.sub_eq_zero_of_le stop] at v
        norm_num [sign]
        exact (g.1 _).trans v
      simpa [sign] using bb
    rw [if_neg stop]
    have l := lt_of_not_ge stop
    have r := ih (Cube.nextScore s p j) (lt_of_lt_of_le (Cube.award_reduces p hj l)
      (Nat.lt_succ_iff.mp hs))
    cases p
    · exact r.trans (win j hj lj)
    exact r.trans (loss j hj l)

theorem interval (k : ℕ) (hn : 0 < n) (hm : 0 < m) :
    0 ≤ F k n m ∧ F k n m ≤ 1 := by
  have law : Barrier k (fun _ _ => 1) := ⟨fun _ => le_rfl,fun _ _ =>
    ⟨1,1,le_rfl,zero_le_one,by norm_num,fun _ _ _ => le_rfl,fun _ _ _ => le_rfl⟩⟩
  have upper : ∀ a b, 0 < a → 0 < b → F k a b ≤ 1 := by
    intro a b ha hb
    rw [F,if_neg ha.ne',if_neg hb.ne']
    exact law.price _
  exact ⟨by linarith only [Contest.flip k hn hm,upper _ _ hm hn],upper _ _ hn hm⟩

#print axioms Barrier.price
#print axioms interval
end
end DoubleSix.Heat
