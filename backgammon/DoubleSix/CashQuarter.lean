import DoubleSix.CashLinear

/-! Four-state example with the same cube protocol. A roll wins one unit
with probability one quarter, otherwise the opponent rolls. No claim
is made that these transitions occur on a backgammon board. -/
namespace DoubleSix.Cash.Quarter
open Code
abbrev Key := Bool × Bool

/-- First bit names the roller. Second bit says the roller owns. -/
def roll (p b : Bool) : Raw Key :=
  .toss 3 (.pay (if p then -1 else 1)) (.next (!p,!b))

def round (s : Key) : Raw Key :=
  if s.2 then
    .fork s.1 (roll s.1 true)
      (.fork (!s.1) (.pay (if s.1 then -1 else 1)) (.raise (roll s.1 false)))
  else roll s.1 false

noncomputable def game : Game Key := fun s => real (round s)

theorem legal : Rules game := by
  constructor
  · rintro ⟨_|_,_|_⟩ <;> norm_num [game,round,roll,real,valid]
  · rintro (_|_) ⟨_|_,_|_⟩ <;> simp [game,round,roll,real,quiet]
  · intro B hb
    rintro ⟨_|_,_|_⟩ <;>
      norm_num [cash,game,round,roll,real,worst,draw,Prob.mix,max_le_iff] <;>
      repeat' first | constructor | linarith
  refine ⟨1,3/4,by norm_num,?_⟩
  rintro ⟨_|_,_|_⟩ <;>
    norm_num [risk,game,round,roll,real,worst,draw,Prob.mix,max_le_iff]

def keys : List Key := [(false,false),(false,true),(true,false),(true,true)]
theorem covered : ∀ s, s ∈ keys := by rintro ⟨_|_,_|_⟩ <;> decide

def extremum (i : Bool) (s : Key) : ℚ :=
  if s.1=i then (if s.2 then 1/7 else 1/28)
  else (if s.2 then -2/7 else -1/7)

def jobs (i : Bool) : Job Key := ⟨keys,round,i,extremum i⟩

theorem fixed (i : Bool) : step game i (liftQ (extremum i)) = liftQ (extremum i) := by
  funext s
  change bell i _ (real (round s)) = _
  rw [← eval_cast]
  apply congrArg (Rat.cast : ℚ → ℝ)
  rcases s with ⟨_|_,_|_⟩ <;> cases i <;> decide +kernel

theorem estimates (a b c d : ℝ) (ha : 1/4+3/4*d=a)
    (hb : 1/4+3/4*c ≤ b) (hc : -1/4+3/4*b=c)
    (hd : min (-1/4+3/4*a) (max (-1) (2*c)) = d) :
    1/28 ≤ a ∧ 1/7 ≤ b ∧ -1/7 ≤ c ∧ -2/7 ≤ d := by
  have one : 1/7 ≤ b := by linarith
  have two : -1/7 ≤ c := by linarith
  have three : -2/7 ≤ d := by
    by_contra! h
    have y := max_eq_right (show -1 ≤ 2*c by linarith)
    rw [y] at hd
    rcases min_choice (-1/4+3/4*a) (2*c) with h|h <;> linarith
  exact ⟨by linarith,one,two,three⟩

theorem least (i : Bool) : IsLeast {x | step game i x = x} (liftQ (extremum i)) := by
  refine ⟨fixed i,?_⟩
  intro x eq
  change step game i x = x at eq
  have p := congrFun eq (i,false)
  have q := congrFun eq (i,true)
  have r := congrFun eq (!i,false)
  have t := congrFun eq (!i,true)
  have e : 1/28 ≤ x (i,false) ∧ 1/7 ≤ x (i,true) ∧ -1/7 ≤ x (!i,false) ∧
      -2/7 ≤ x (!i,true) := by
    cases i <;> norm_num [step,game,round,roll,real,bell,signed,draw,Prob.mix] at p q r t
    all_goals
      rw [r] at t
      apply estimates
      · exact p
      · exact (le_max_left _ _).trans q.le
      · simpa only [neg_div] using r
      · simpa only [neg_div] using t
  rintro ⟨_|_,_|_⟩ <;> cases i <;>
    norm_num [liftQ,extremum] at e ⊢ <;> linarith

theorem sound (i : Bool) : (jobs i).Sound game := by
  refine ⟨covered,fun _ => rfl,legal,least i,?_⟩
  rintro ⟨_|_,_|_⟩ <;> cases i <;> norm_num [liftQ,extremum,jobs,abs_le]

#print axioms sound
end DoubleSix.Cash.Quarter
