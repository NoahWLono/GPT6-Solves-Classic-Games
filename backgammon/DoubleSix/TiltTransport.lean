import DoubleSix.TiltBox

/-! Transport a tilted one-turn calculation from normalized units to
the finite game. The duplicated top label is always projected to
the restricted owner, who cannot offer again. -/
namespace DoubleSix.Tilt
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena DoubleSix.Unlimited
open DoubleSix.Personal (Levels ArenaNode e owner stake project pull permit)
open DoubleSix.Transport (roll formula)
open DoubleSix.Bear (rolls)

variable {h : ℕ}

noncomputable abbrev gameAt (r : ℝ) (h : ℕ) := trial (h+1) h r

theorem permission (r : ℝ) (p : Bool) (c : Levels h) :
    (gameAt r h).canOffer p c = permit true p c := by
  apply Bool.eq_iff_iff.mpr
  rw [offer]
  by_cases live : e c < h+1
  · have own : owner true c = (decode c).owner := if_pos live
    have room : amount c < 2^h ↔ e c < h :=
      ⟨from_price,price_lt⟩
    have a : (decode c).exponent < h+1 := live
    cases p <;> simp [permit,own,a,room,owns]
  have closed : ¬(decode c).exponent < h+1 := live
  simp only [closed,false_and,false_iff]
  exact fun q => live (Personal.below _ q)

theorem stake_reward (r : ℝ) (p : Bool) (c : Levels h) (l : Side) :
    (gameAt r h).win p c l =
      stake c * reward r p (Cube.factor l false Cube.center) := by
  change reward r p (Cube.stake (decode c) * Cube.factor l false (decode c)) = _
  rw [Contest.award_points]
  unfold stake reward
  cases p <;> simp only [if_true,Bool.false_eq_true,if_false,Nat.cast_mul]
  ring

theorem stake_pass (r : ℝ) (p : Bool) (c : Levels h) :
    (gameAt r h).pass p c = stake c * (if p then -r else 1) := by
  change reward r p (Cube.stake (decode c)) = _
  unfold stake reward
  cases p <;> simp only [if_true,Bool.false_eq_true,if_false] <;> ring

theorem stake_action (r : ℝ) (x : Vector) (s : ArenaNode h) (d : Roll) :
    fold (pay _ (pull true x)) (choices (gameAt r h) s s.2.2 d) =
      stake s.2.2 * action r x (project true s) d := by
  let w := project true s
  have eq (t : Plays s d) :
      pay _ (pull true x) (next (gameAt r h) s s.2.2 d t) =
      stake s.2.2 * cash r x (next basic w w.2.2 d t) := by
    by_cases g : finished t.val.2.swap
    · rw [terminal_cash _ _ _ _ _ g]
      simp only [pay,next,dif_pos g,Sum.elim_inl,id]
      exact stake_reward r _ _ _
    simp only [pay,cash,next,dif_neg g,Sum.elim_inr]
    rfl
  apply le_antisymm
  · exact Transport.tree_le s.2.1 _ _ (next (gameAt r h) s s.2.2 d)
      (next basic w w.2.2 d) (Personal.pos s.2.2).le (fun t => (eq t).le) (base s d) _
  exact Transport.tree_ge s.2.1 _ _ (next (gameAt r h) s s.2.2 d)
    (next basic w w.2.2 d) (Personal.pos s.2.2).le (fun t => (eq t).ge) (base s d) _

theorem stake_rolled (r : ℝ) (x : Vector) (b : Position) (p : Bool) (c : Levels h) :
    roll (gameAt r h) (pull true x) b p c = stake c * rolled r x (b,p,owner true c) := by
  let s : ArenaNode h := (b,p,c)
  let f := fun d => fold (pay _ (pull true x)) (choices (gameAt r h) s c d)
  change (rolls.map f).sum/36 = stake c * ((rolls.map (action r x (project true s))).sum/36)
  rw [← mul_div_assoc]
  congr 1
  generalize rolls = l
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,mul_add,ih]
    exact congrArg (· + _) (stake_action r x s d)

#print axioms stake_action
end DoubleSix.Tilt
