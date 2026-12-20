import DoubleSix.CapMirror

/-! An owned game with a symmetric cap, expressed exactly as one
personal restriction. The owner and cap may be arbitrary. -/
namespace DoubleSix.CapParity
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Coordinate DoubleSix.Unlimited
noncomputable section

variable {k n : ℕ} {i q : Bool}
variable {x c : Capped k} {y d : Personal.Levels (n+1)}

theorem mirror (x : Capped k) (y : Personal.Levels (n+1)) (q j : Bool) :
    Mirror (Full.money k j) (Personal.money q j (n+1)) (Align q x y) (num x) (num y) := by
  constructor
  · intro c d a p l
    have price : chips c / chips x = chips d / chips y := a.1
    rw [quote,quote]
    simp only [Full.money,layer,Personal.money,Executable.terms,unitRoll,Personal.stake,a.ident]
    have same : Cube.factor l j
        ⟨if (decode c).owner.isSome then 1 else 0,(decode c).owner⟩ =
        Cube.factor l j (decode c) := rfl
    cases p <;> simp only [same,if_false,if_true,Bool.false_eq_true,Rat.cast_neg,Rat.cast_natCast,
      Nat.cast_mul,neg_div,mul_neg]
    · change chips c * _ / chips x = chips d * _ / chips y
      rw [mul_div_right_comm,mul_div_right_comm (chips d),price]
    change -(chips c * _ / chips x) = -(chips d * _ / chips y)
    rw [mul_div_right_comm,mul_div_right_comm (chips d),price]
  · intro c d a p
    simpa only [Full.money,layer,Personal.money,Bool.and_true] using a.offer p
  intro c d a p h
  change (eligible p c && true) = true at h
  rw [Bool.and_true] at h
  refine ⟨?_,a.next h⟩
  rw [quote,quote]
  have price := a.1
  cases p <;> simp [Full.money,layer,Personal.money,Personal.stake,neg_div] <;> exact price

def node (b : Position) (p i : Bool) : Node := (b,p,some i)
def bounded (j : Bool) (b : Position) (p : Bool) (c : Capped k) :=
  value _ (game (Full.money k j)) (b,p,c) / chips c

theorem personal (j : Bool) (b : Position) (p : Bool) (own : (decode c).owner = some i)
    (levels : (decode c).exponent+n=k) :
    bounded j b p c = Personal.normalized (last i n) j n (node b p i) := by
  let y := (Personal.seed n (node b p i)).2.2
  have rel : Align (last i n) c y c y := by
    refine ⟨by rw [div_self (positive c).ne',div_self (positive y).ne'],i,n,own,rfl,levels,?_,rfl⟩
    change 1+n=n+1
    omega
  have r := (mirror c y (last i n) j).values (by simp [num,Units.eval]) rel b p
  rw [quote,quote] at r
  exact r

theorem sides (j : Bool) {f : Node → ℝ} (hf : F j f = f)
    (b : Position) (p : Bool) (own : (decode c).owner=some i)
    (levels : (decode c).exponent+n=k) :
    if last i n then f (node b p i) ≤ bounded j b p c else bounded j b p c ≤ f (node b p i) := by
  rw [personal j b p own levels]
  cases last i n
  · exact (Personal.extremal_bound j hf _ _).1
  exact (Personal.extremal_bound j hf _ _).2

theorem reply_even (j : Bool) {f : Node → ℝ} (hf : F j f = f)
    (b : Position) (own : (decode c).owner=some true)
    (levels : (decode c).exponent+2*n=k) :
    f (node b false true) ≤ bounded j b false c := by
  simpa only [even,if_true] using sides j hf b false own levels

theorem reply_odd (j : Bool) {f : Node → ℝ} (hf : F j f = f)
    (b : Position) (own : (decode c).owner=some true)
    (levels : (decode c).exponent+(2*n+1)=k) :
    bounded j b false c ≤ f (node b false true) := by
  simpa only [odd,Bool.not_true,Bool.false_eq_true,if_false] using sides j hf b false own levels

#print axioms personal
#print axioms reply_even
#print axioms reply_odd

end
end DoubleSix.CapParity
