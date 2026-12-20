import DoubleSix.Cell
import DoubleSix.Match

/-! Finite labels for the value of a whole game as a function
of all terminal rewards. The label includes one choice pattern for
the opening and one for each full-board Bellman row. -/
namespace DoubleSix.Cell
open DoubleSix.Segment DoubleSix.Full DoubleSix.Arena DoubleSix.Rules
open DoubleSix.Bear (rolls)
noncomputable section

abbrev Prize := Bool → ℕ → ℝ
abbrev Grid (k : ℕ) := Prize × (State (Capped k) → ℝ)
def half (u v : Prize) : Prize := fun p j => (u p j + v p j)/2

variable {k : ℕ}
def combine (t : ℝ) (u v : Prize) : Prize := fun p j => mix t (u p j) (v p j)
def mid (t : ℝ) (x y : Grid k) : Grid k := (combine t x.1 y.1,fun s => mix t (x.2 s) (y.2 s))
variable (live : Bool → ℕ → Bool)

def terms (x : Grid k) := layer k false live x.1
def row (x : Grid k) := T _ (game (terms live x)) x.2

theorem played (s : State (Capped k)) (c : Capped k) (d : Roll) (t : Plays s d) :
    Pieces mid (fun x : Grid k => pay _ x.2 (next (terms live x) s c d t)) := by
  apply single
  intro a b z p h
  by_cases e : finished t.val.2.swap
  · simp only [next,dif_pos e,pay,Sum.elim_inl,id]
    rfl
  simp only [next,dif_neg e,pay,Sum.elim_inr]
  rfl

theorem checker (s : State (Capped k)) (c : Capped k) (d : Roll) :
    Pieces mid (fun x : Grid k => fold (pay _ x.2) (choices (terms live x) s c d)) :=
  trees s.2.1 (base s d) (moves s.1.val d.1 d.2).attach
    (fun x : Grid k => pay _ x.2) (fun x => next (terms live x) s c d) (played live s c d)

theorem rolled (b : Position) (p : Bool) (c : Capped k) :
    Pieces mid (fun x : Grid k => Transport.roll (terms live x) x.2 b p c) :=
  (sum rolls (fun (x : Grid k) d => fold (pay _ x.2) (choices (terms live x) (b,p,c) c d))
    (checker live (b,p,c) c)).div 36

theorem decision (s : State (Capped k)) : Pieces mid (fun x : Grid k => row live x s) := by
  obtain ⟨b,p,c⟩ := s
  have pass : Pieces mid (fun x : Grid k => (terms live x).pass p c) := single (by intros; rfl)
  have outer := rolled live b p c
  have inner := rolled live b p (accept p c)
  simp only [row,Transport.formula]
  by_cases e : (eligible p c && live p (Cube.stake (decode c))) = true
  · have offered (x : Grid k) : (terms live x).canOffer p c = true := e
    simp only [offered,if_true]
    cases p <;> simp only [Bool.false_eq_true,if_true,if_false]
    · exact outer.max (pass.min inner)
    exact outer.min (pass.max inner)
  have quiet (x : Grid k) : ¬ (terms live x).canOffer p c = true := e
  simp only [if_neg (quiet _)]
  exact outer

def start (x : Grid k) (d : Roll) :=
  fold (pay _ x.2) (choices (terms live x) (initial,decide (d.1<d.2),none) none d)
def total (x : Grid k) := (Cube.opening.map (start live x)).sum / 30
def solve (k : ℕ) (u : Prize) : Grid k := (u,value _ (game (layer k false live u)))

theorem opening (k : ℕ) : Pieces mid (total (k:=k) live) :=
  (sum Cube.opening (start (k:=k) live) (fun d =>
    checker live (initial,decide (d.1<d.2),none) none d)).div 30

theorem price (k : ℕ) : Pieces combine (fun f => openingValue (layer k false live f)) := by
  obtain ⟨I,fi,t,l⟩ := together (row (k:=k) live) (decision live)
  obtain ⟨J,fj,q,r⟩ := opening live k
  refine ⟨I × J,inferInstance,fun a => (t (solve live k a),q (solve live k a)),?_⟩
  intro a b e z p h
  simp only [Prod.mk.injEq] at e
  have fix (u : Prize) : row live (solve live k u) = (solve live k u).2 := equation _ _
  have eq : mid z (solve live k a) (solve live k b) = solve live k (combine z a b) := by
    refine Prod.ext rfl ?_
    refine (Arena.unique _ (game (layer k false live (combine z a b)))).unique ?_ (equation _ _)
    funext s
    have w := l _ _ e.1 z p h s
    rw [fix,fix] at w
    exact w
  have w := r _ _ e.2 z p h
  rw [eq] at w
  exact w

theorem half_price (k : ℕ) :
    ∃ I : Type, Finite I ∧ ∃ tag : Prize → I, ∀ a b, tag a = tag b →
      openingValue (layer k false live (half a b)) =
      (openingValue (layer k false live a) + openingValue (layer k false live b))/2 := by
  obtain ⟨I,fi,t,e⟩ := price live k
  refine ⟨I,fi,t,fun a b h => ?_⟩
  have w := e a b h (1/2) (by norm_num) (by norm_num)
  have eq : combine (1/2) a b = half a b := by funext p j; unfold combine mix half; ring
  rw [eq,mix] at w
  linarith only [w]

#print axioms price
end
end DoubleSix.Cell
