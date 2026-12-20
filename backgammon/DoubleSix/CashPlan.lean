import DoubleSix.CashLimit
import DoubleSix.CashFee

/-! Deterministic fallback after the opponent first departs from an
extremal comparison. The horizon at a decision is shared by every
part of the current turn, including the mandatory post-take roll. -/
namespace DoubleSix.Cash
open Function
noncomputable section
variable {S D : Type} {G : Game S} {i : Bool} {a v : S → ℝ}

abbrev Mode := Option ℕ

def pick (i : Bool) (x : S → ℝ) : Tree S → Prob
| .fork _ l r => if bell i x r ≤ bell i x l then Prob.left else Prob.right
| _ => Prob.left

def monitor (i : Bool) (a : S → ℝ) (n : ℕ) (l r : Tree S) :=
  if bell i a r < bell i a l then some (n+1) else none

namespace Witness
variable (w : Witness G i a)
def play : Mode → Tree S → Prob
| none => pick i w.v
| some 0 => fun _ => Prob.left
| some (m+1) => pick i (ordinary G i m)

def watch : Mode → Tree S → Bool → Mode
| some m,.next _,_ => some (m-1)
| none,.fork p l r,b =>
  if p=i then none else if b then monitor i a w.n l r else monitor i a w.n r l
| z,_,_ => z

def actor : Actor S Mode := ⟨w.play,w.watch⟩

def promise (s : S) (c : Mode) :=
  match c with
  | none => a s
  | some m => ordinary G i m s

-- The witness is included so that G, i, a can be inferred.
def credit (_w : Witness G i a) : Price S Mode D := fun s c _ => @promise S G i a s c

end Witness

theorem same_choice (le : v ≤ a) {l r : Tree S}
    (gap : bell i a l < bell i a r → bell i a l < bell i v r)
    (order : bell i v r ≤ bell i v l) : bell i a r ≤ bell i a l := by
  exact le_of_not_gt fun q => (not_le.mpr (gap q)) (order.trans (bell_mono i le l))

namespace Witness
variable (w : Witness G i a) (τ : Actor S D)

theorem stop_gain {t : Tree S} (ok : valid t) (q : quiet i t) (d : D) :
    -4 ≤ one i w.actor τ 2 (signed i) w.credit t (some 0) d := by
  induction t generalizing d with
  | pay r =>
    change -4 ≤ signed i r
    have p : |signed i r| ≤ 3 := (abs_signed i r).le.trans ok.2
    linarith [(abs_le.mp p).1]
  | next _ => exact le_rfl
  | fork p l r x y =>
    by_cases e : p=i
    · simp only [one,decideAt,if_pos e,actor,play,Prob.use_left,watch]
      exact x ok.1 q.1 _
    simp only [one,actor,watch]
    exact Prob.lower _ (x ok.1 q.1 _) (y ok.2 (q.2 e) _)
  | toss p l r x y =>
    simp only [one,actor,watch]
    exact p.lower (x ok.1 q.1 _) (y ok.2 q.2 _)
  | raise t ih => exact q.elim

theorem reserve (m : ℕ) (t : Tree S) (d : D) :
    bell i (ordinary G i m) t ≤
    one i w.actor τ 2 (signed i) w.credit t (some (m+1)) d := by
  induction t generalizing d with
  | pay _ | next _ => exact le_rfl
  | fork p l r x y =>
    simp only [bell,one,decideAt,actor,watch]
    by_cases e : p=i
    · simp only [if_pos e,play,pick]
      split
      next h => rw [Prob.use_left,max_eq_left h]; exact x _
      next h => rw [Prob.use_right,max_eq_right (le_of_not_ge h)]; exact y _
    simp only [if_neg e]
    exact Prob.lower _ (min_le_of_left_le (x _)) (min_le_of_right_le (y _))
  | toss p l r x y =>
    simp only [bell,one,actor,watch]
    exact p.mono (x _) (y _)
  | raise t ih =>
    simp only [bell,one,actor,watch]
    exact mul_le_mul_of_nonneg_left (ih _) (by norm_num)

end Witness
end
end DoubleSix.Cash
