import DoubleSix.Coordinate
import DoubleSix.Stabilize

/-! The full fifteen-checker post-Crawford operator has the abstract
opening law. All cube contexts used here are actual instances of Full. -/
namespace DoubleSix.Boundary
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena
open DoubleSix.Series DoubleSix.Coordinate

noncomputable def unit : Coordinate.Units := ⟨1,0,zero_le_one⟩
noncomputable def probability : Coordinate.Units := ⟨1/2,1/2,by norm_num⟩
noncomputable def scale (a : ℝ) (h : 0 ≤ a) : Coordinate.Units := ⟨a,0,h⟩

@[simp] theorem identity (x : ℝ) : unit.eval x = x := by simp [unit,Coordinate.Units.eval]

@[simp] theorem scaled {a : ℝ} (h : 0 ≤ a) (x : ℝ) :
    (scale a h).eval x = a*x := by simp [scale,Coordinate.Units.eval]

theorem chance (x : ℝ) : probability.eval x = (1+x)/2 := by
  unfold probability Coordinate.Units.eval
  dsimp
  ring

theorem reflects {x y} : probability.eval x ≤ probability.eval y ↔ x ≤ y := by
  rw [chance,chance]
  constructor <;> intro h <;> linarith

def paid := Post.paid (show 0 < 1 by decide)
def stake (c : Capped 1) : ℕ := if c = none then 1 else 2

def points (c : Capped 1) (l : Side) : ℕ := stake c * Cube.factor l false Cube.center

theorem pts (c : Capped 1) (l : Side) : Award (points c l) := by
  unfold Award points stake Cube.factor
  split_ifs <;> decide

noncomputable def terms (v : Reward) : Terms (Capped 1) where
  canOffer p c := !p && decide (c=none)
  accepted _ _ := paid
  pass _ _ := v 1
  win p c l := if p then 0 else v (points c l)

noncomputable def H : Opening := fun v => openingValue (terms v)

/-- Payoffs of the two systems agree or are ordered on each possible award. -/
theorem same {v w : Reward} {a b : Coordinate.Units}
    (zero : a.eval 0 = b.eval 0)
    (wins : ∀ j, Award j → a.eval (v j) ≤ b.eval (w j)) :
    Compare (terms v) (terms w) Eq a b := by
  constructor
  · rintro c _ rfl
    exact ⟨rfl,rfl⟩
  · rintro c _ rfl p l
    cases p
    · exact wins _ (pts c l)
    · exact zero.le
  · rintro c _ rfl h
    exact Or.inr ⟨h,wins _ ⟨by decide,by decide⟩,rfl⟩

theorem order {v w : Reward} (h : ∀ j, Award j → v j ≤ w j) : H v ≤ H w := by
  have c := same (v:=v) (w:=w) (a:=unit) (b:=unit) rfl (by simpa using h)
  simpa [H] using c.opening (i:=0) (j:=0) rfl rfl

theorem hom {a : ℝ} (p : 0 ≤ a) (v : Reward) : H (fun j => a*v j) = a * H v := by
  let w := fun j => a*v j
  have zero : unit.eval 0 = (scale a p).eval 0 := by simp
  have wv := same (v:=w) (w:=v) zero (by simp [w])
  have vw := same (v:=v) (w:=w) zero.symm (by simp [w])
  have e := le_antisymm (wv.opening zero rfl) (vw.opening zero.symm rfl)
  simpa [H,w] using e

def score (n : ℕ) (used : Bool := true) : Cube.Score :=
  ⟨fun p => if p then 1 else n,used⟩

noncomputable def system (k n : ℕ) (used : Bool := true) :=
  matchLayer k (score n used) (settle (fresh k) (score n used))

noncomputable def P (k : ℕ) : Reward :=
  fun n => if n=0 then 1 else probability.eval (fresh k (score n true))

theorem score_one (u : Bool) : score 1 u = ⟨fun _ => 1,u⟩ := by
  unfold score
  simp

theorem first (k : ℕ) : P k 1 = 1/2 := by
  simp [P,score_one,Exchange.match_fair,chance]

theorem tied (k : ℕ) (p : Bool) : (system k 1 true).canOffer p none = false := by
  simp [system,score_one,matchLayer,layer,decode,Cube.stake,Cube.center]

theorem factor_pos (l : Side) (c : Cube.Cube) : 0 < Cube.factor l false c := by
  unfold Cube.factor
  split_ifs <;> decide

theorem tied_win (k : ℕ) (p : Bool) (l : Side) :
    probability.eval ((system k 1 true).win p none l) = if p then 0 else 1 := by
  have pos := factor_pos l Cube.center
  change probability.eval (settle _ _ _ (1 * Cube.factor l false Cube.center)) = _
  rw [one_mul,settle,if_neg (by omega),if_pos]
  · cases p <;> norm_num [chance,sign]
  rw [score_one]
  exact pos

theorem fair : H (fun _ => 1) = 1/2 := by
  let v : Reward := fun _ => 1
  let t := system 1 1 true
  let R := fun (_ : Capped 1) (d : Capped 1) => d=none
  have f : Compare (terms v) t R unit probability := by
    constructor
    · rintro c d rfl
      exact ⟨rfl,tied _ _⟩
    · rintro c d rfl p l
      rw [identity,show t=system 1 1 true from rfl,tied_win]
      exact le_rfl
    · intro c d z _
      exact Or.inl z
  have g : Compare t (terms v) (fun d c => R c d) probability unit := by
    constructor
    · rintro d c rfl
      exact ⟨tied _ _,rfl⟩
    · rintro d c rfl p l
      rw [identity,show t=system 1 1 true from rfl,tied_win]
      exact le_rfl
    · rintro d c rfl h
      rw [show t=system 1 1 true from rfl,tied] at h
      contradiction
  have z : unit.eval (1/2) = probability.eval 0 := by norm_num [chance]
  have eq := le_antisymm (f.opening z rfl) (g.opening z.symm rfl)
  have top : openingValue t = fresh 1 (score 1 true) := congrFun (score_equation _) _
  rw [identity,top,score_one,Exchange.match_fair,chance] at eq
  change openingValue (terms v) = _
  simpa using eq

theorem law : Law H := ⟨fun h => order h,fun p v => hom p v,fair⟩

#print axioms law
end DoubleSix.Boundary
