import DoubleSix.Full
import DoubleSix.Saddle
import DoubleSix.Input

namespace DoubleSix.Full
open Arena Rules

def setup : Board := (Money.start,Money.start)

theorem setup_valid : Valid 15 setup := by
  unfold Valid setup
  decide +kernel

def initial : Position := by
  refine ⟨setup,setup_valid,?_,?_⟩
  · exact fun h => False.elim ((by decide : 25 ∉ setup.1) h)
  · have a : active Money.start := ⟨6,by decide,by decide⟩
    exact fun h => h.elim (fun x => x a) (fun x => x a)

variable {k : Nat}

noncomputable def first (terms : Terms (Capped k)) (r : Roll) : ℝ :=
  let v := value _ (game terms)
  let s : State (Capped k) := (initial,decide (r.1 < r.2),none)
  fold (pay _ v) (choices terms s none r)

noncomputable def openingValue (terms : Terms (Capped k)) : ℝ :=
  (Cube.opening.map (first terms)).sum / 30

def sign (t : Bool) : ℝ := if t then -1 else 1

noncomputable def settle (f : Cube.Score → ℝ) (s : Cube.Score) (t : Bool) (points : Nat) : ℝ :=
  if points = 0 then 0 else if s.away t ≤ points then sign t
  else f (Cube.nextScore s t points)

noncomputable def openingOp (k : Nat) (f : Cube.Score → ℝ) (s : Cube.Score) :=
  openingValue (matchLayer k s (settle f s))

/-- Recursion on strictly smaller away scores. Zero is a dummy branch
for the general type of award functions and is never a legal stake. -/
noncomputable def fresh (k : Nat) (s : Cube.Score) : ℝ :=
  openingValue (matchLayer k s (fun t points =>
    if _h : points = 0 then 0 else if _w : s.away t ≤ points then sign t
    else fresh k (Cube.nextScore s t points)))
termination_by Cube.remaining s
decreasing_by
  exact Cube.award_reduces t (by omega) (by omega)

theorem score_equation (k : Nat) : openingOp k (fresh k) = fresh k := by
  funext s
  conv => rhs; rw [fresh]
  unfold openingOp settle
  simp

theorem score_unique (f : Cube.Score → ℝ) (eq : openingOp k f = f) :
    f = fresh k := by
  have aux (n : Nat) : ∀ s, Cube.remaining s < n → f s = fresh k s := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro s hs
      have e : settle f s = settle (fresh k) s := by
        funext t p
        unfold settle
        split
        · rfl
        split
        · rfl
        · exact ih _ (Nat.lt_of_lt_of_le (Cube.award_reduces t (by omega) (by omega))
            (Nat.le_of_lt_succ hs))
      calc
        f s = openingOp k f s := congrFun eq.symm s
        _ = openingOp k (fresh k) s := by unfold openingOp; rw [e]
        _ = fresh k s := congrFun (score_equation _) s
  exact funext (fun s => aux _ s (Nat.lt_succ_self _))

theorem unique_openings (k : Nat) : ∃! f, openingOp k f = f :=
  ⟨fresh k,score_equation k,fun f h => score_unique f h⟩

theorem score_bound {s : Cube.Score} {L : Nat} (init : ∀ t, s.away t ≤ L)
    (t : Bool) (p : Nat) : ∀ q, (Cube.nextScore s t p).away q ≤ L := by
  intro q
  have a := init q
  simp only [Cube.nextScore]
  split <;> omega

/-- Exponent cap L is redundant at every valid score of a match to L. -/
theorem sufficient {L : Nat} {s : Cube.Score} (limit : ∀ p, s.away p ≤ L)
    (c : Capped L) (t : Bool) (award : Bool → Nat → ℝ) :
    (matchLayer L s award).canOffer t c = true ↔
      Cube.Offer (decode c) t none (some s) := by
  rw [match_offer]
  constructor
  · exact fun h => ⟨h.1,by simp,h.2.2⟩
  · intro h
    refine ⟨h.1,?_,h.2.2⟩
    have ht := (h.2.2 s rfl).2
    unfold Cube.stake at ht
    have pow := Nat.lt_two_pow_self (n := (decode c).exponent)
    have lim := limit t
    intro k e
    cases e
    omega

noncomputable def matchValue (L : Nat) (s : Cube.Score) :=
  value _ (game (matchLayer L s (settle (fresh L) s)))

noncomputable def startValue (L : Nat) :=
  fresh L ⟨fun _ => L,false⟩

#print axioms unique_openings
#print axioms sufficient
end DoubleSix.Full
