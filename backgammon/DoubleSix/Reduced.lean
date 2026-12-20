import Std

/-! Two checkers each, four quadrants of h points, two fair two-sided
dice. This is a specified variant, never a quotient of standard play. -/
namespace DoubleSix.Reduced

abbrev Side := Nat × Nat
abbrev Board := Side × Side
abbrev Roll := Nat × Nat
def bar (h : Nat) := 4*h+1
def rank (a : Side) := a.2*(a.2+1)/2+a.1
def ordered (x y : Nat) : Side := (min x y,max x y)
def contains (b : Side) (p : Nat) := b.1=p ∨ b.2=p
def other (a : Side) (p : Nat) := if a.1=p then a.2 else a.1
def live (h : Nat) (a : Side) : Prop := a.1 ≤ a.2 ∧ 0 < a.2 ∧ a.2 ≤ bar h
def clear (h : Nat) (b : Side) (p : Nat) :=
  p=0 ∨ p=bar h ∨ (b.1 ≠ bar h-p ∧ b.2 ≠ bar h-p)
def legal (h : Nat) (b : Board) :=
  live h b.1 ∧ live h b.2 ∧ clear h b.2 b.1.1 ∧ clear h b.2 b.1.2

instance (b : Side) (p : Nat) : Decidable (contains b p) := by unfold contains; infer_instance
instance (h : Nat) (b : Board) : Decidable (legal h b) := by
  unfold legal live clear; infer_instance

def sides (h : Nat) : List Side :=
  (List.range (bar h + 1)).flatMap fun j => (List.range (j+1)).map (·,j)

def sources (a : Side) := if a.1=a.2 then [a.1] else [a.1,a.2]

def allowed (h : Nat) (b : Board) (d p : Nat) : Prop :=
  0 < p ∧ (b.1.2 = bar h → p = bar h) ∧
  (if d < p then b.2.1 ≠ bar h-(p-d) ∨ b.2.2 ≠ bar h-(p-d)
   else b.1.2 ≤ h ∧ (p=d ∨ p=b.1.2))

instance (h : Nat) (b : Board) (d p : Nat) : Decidable (allowed h b d p) := by
  unfold allowed; infer_instance

def move (h : Nat) (b : Board) (d p : Nat) : Board :=
  let q := p-d
  let u := bar h-q
  (ordered q (other b.1 p),
    if 0 < q ∧ contains b.2 u then (other b.2 u,bar h) else b.2)

def next (h : Nat) (b : Board) (d : Nat) : List Board :=
  ((sources b.1).filter fun p => decide (allowed h b d p)).map (move h b d)

-- Keep even short prefixes. A global priority filter follows.
def prefixes (h : Nat) (b : Board) : List Nat → List (Nat × Board)
  | [] => [(0,b)]
  | d::ds => (0,b) :: (next h b d).flatMap fun z =>
      (prefixes h z ds).map fun t => (t.1+1,t.2)

def orders (r : Roll) :=
  if r.1=r.2 then [[r.1,r.1,r.1,r.1]] else [[r.1,r.2],[r.2,r.1]]

def priority (ds : List Nat) (k : Nat) := if k=1 then ds.headD 0 else 3*k

def candidates (h : Nat) (b : Board) (d : Roll) : List (Nat × Board) :=
  (orders d).flatMap fun ds =>
    (prefixes h b ds).map fun z => (priority ds z.1,z.2.swap)

def endpoints (h : Nat) (b : Board) (d : Roll) : List Board :=
  let a := candidates h b d
  let k := (a.map Prod.fst).foldr max 0
  (a.filter fun z => z.1=k).map Prod.snd

-- s is the losing side at an ordinary terminal. The other checker may
-- have been hit during the final turn.
def multiplier (h : Nat) (single : Bool) (s : Side) :=
  if single ∨ s.1=0 then 1 else if bar h-h ≤ s.2 then 3 else 2

def terminal (b : Board) := b.2.2=0
instance (b : Board) : Decidable (terminal b) := by unfold terminal; infer_instance

def rolls : List Roll := [(1,1),(1,2),(2,1),(2,2)]
structure Data where
  scale : Bool → Nat
  value : Bool → Board → Nat
  weight : Board → Nat
  limit : Nat

-- Values are coded as (equity + 3) times scale in natural numbers.
def child (h : Nat) (t : Data) (v : Bool) (b : Board) :=
  if terminal b then (3 - multiplier h v b.1)*t.scale v else t.value v b

def time (t : Data) (b : Board) := if terminal b then 0 else t.weight b

def best (h : Nat) (t : Data) (v : Bool) (b : Board) (d : Roll) :=
  ((endpoints h b d).map (child h t v)).foldr min (6*t.scale v)

def longest (h : Nat) (t : Data) (b : Board) (d : Roll) :=
  ((endpoints h b d).map (time t)).foldr max 0

def row (h : Nat) (t : Data) (v : Bool) (b : Board) :=
  t.value v b ≤ 6*t.scale v ∧
  4*t.value v b + (rolls.map (best h t v b)).sum = 24*t.scale v

def closed (h : Nat) (b : Board) (d : Roll) := endpoints h b d ≠ [] ∧
  ∀ z ∈ endpoints h b d, terminal z ∨ legal h z

def check (h : Nat) (t : Data) (b : Board) : Prop :=
  (∀ d ∈ rolls, closed h b d) ∧
  row h t false b ∧ row h t true b ∧
  t.weight b ≤ t.limit ∧ 4 + (rolls.map (longest h t b)).sum ≤ 4*t.weight b

instance (h : Nat) (t : Data) (b : Board) : Decidable (check h t b) := by
  unfold check closed row
  infer_instance

def certificate (h : Nat) (t : Data) :=
  0 < t.scale false ∧ 0 < t.scale true ∧
  ∀ a ∈ sides h, ∀ b ∈ sides h, legal h (a,b) → check h t (a,b)
instance (h : Nat) (t : Data) : Decidable (certificate h t) := by
  unfold certificate
  infer_instance

end DoubleSix.Reduced

namespace DoubleSix.Reduced
def audit (h : Nat) (t : Data) (a : Side) := (sides h).all fun b =>
  !decide (legal h (a,b)) || decide (check h t (a,b))

def Chain (h : Nat) (t : Data) : List Side → Prop
| [] => True
| a::l => audit h t a = true ∧ Chain h t l

theorem chain_sound (h : Nat) (t : Data) (first : 0 < t.scale false)
    (second : 0 < t.scale true) (ok : Chain h t (sides h)) : certificate h t := by
  have each (l : List Side) (c : Chain h t l) : ∀ a ∈ l, audit h t a = true := by
    induction l with
    | nil => simp
    | cons a l ih =>
      intro b h
      rcases List.mem_cons.mp h with rfl|m
      · exact c.1
      · exact ih c.2 _ m
  refine ⟨first,second,?_⟩
  intro a ha b hb good
  have yes := List.all_eq_true.mp (each _ ok a ha) b hb
  simpa [good] using yes
end DoubleSix.Reduced
