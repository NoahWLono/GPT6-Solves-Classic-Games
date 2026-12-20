import DoubleSix.CashEngine
import DoubleSix.CashQuarter

/-! Recover both different vectors from just the transition programs.
The analytic reference prices occur only in proofs and comparisons. -/
namespace DoubleSix.Cash.Quarter
open Code Pivot
def inputs (i : Bool) : Program Key := ⟨keys,round,i⟩

theorem target (i : Bool) : (inputs i).Target game (liftQ (extremum i)) :=
  ⟨covered,fun _ => rfl,legal,least i,(sound i).inside⟩

def computed (i : Bool) := (inputs i).run (target i).terminates

theorem identity (i : Bool) : (computed i).amount = extremum i := by
  funext s
  have h := congrFun ((computed i).solves (target i)) s
  simpa only [liftQ,Rat.cast_inj] using h

def report (i : Bool) :=
  let r := computed i
  (r.final.n,keys.map r.amount,r.pick none (round (i,true)),
    r.watch none (round (!i,true)) true,r.watch none (round (!i,true)) false)

#print axioms identity
#eval report false
#eval report true
end DoubleSix.Cash.Quarter
