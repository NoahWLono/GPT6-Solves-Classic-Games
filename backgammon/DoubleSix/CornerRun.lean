import DoubleSix.CornerResult

namespace DoubleSix.Reduced.Corner
open DoubleSix.Cash
open Place

def report (i : Bool) :=
  let r := solution i
  let response := Code.Raw.fork i (.pay (unitPay (!i))) (.raise (drawDice barOne (!i) false))
  (r.final.n,r.amount (barOne,i,false),r.amount (barOne,i,true),
    r.amount (barOne,!i,false),r.amount (barOne,!i,true),
    r.pick none (machine (barOne,i,true)),r.pick none response,
    r.watch none (machine (barOne,!i,true)) true,r.pick (some 0) response)

theorem correct (i : Bool) : Code.liftQ (solution i).amount = table i :=
  (solution i).solves (model i)

#print axioms correct
#eval report false
#eval report true
end DoubleSix.Reduced.Corner
