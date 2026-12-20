import DoubleSix.CashQuarter

/-! Independently optimal safe controllers do not necessarily form
a saddle. The test game has a strict gap at every one of its roots. -/
namespace DoubleSix.Cash.Quarter
open Code

def solve (i : Bool) := (jobs i).fast (sound i).terminates
noncomputable def bot (i : Bool) := ((sound i).scheme (solve i)).actor

theorem optimal (i : Bool) (s : Key) :
    Entry.Security game i (bot i) (game s) none (extremum i s) ∧
    IsGreatest (Entry.guarantees game i (game s)) (extremum i s : ℝ) :=
  (sound i).optimum _ _

theorem separated (s : Key) : (extremum false s : ℝ) < -(extremum true s : ℝ) := by
  rcases s with ⟨_|_,_|_⟩ <;> norm_num [extremum]

theorem impossible (s : Key) : ¬ Entry.saddle game (game s) := by
  have e := separated s
  have u := Entry.eq_iff e.le (optimal false s).2
    (by simpa only [neg_neg] using (optimal true s).2)
  exact fun h => e.ne (u.mp h)

def demo (i : Bool) :=
  let J := jobs i
  let q := solve i
  let value := q.val.x
  let A := round (i,true)
  let B := round (!i,true)
  let reply := Raw.fork i (.pay (if !i then -1 else 1)) (.raise (roll (!i) false))
  (q.val.n, keys.map value, J.act q none A, J.act q none reply,
    J.track q none B true, J.track q none B false, J.act q (some 0) reply)

#print axioms optimal
#print axioms impossible
#eval demo false
#eval demo true
end DoubleSix.Cash.Quarter
