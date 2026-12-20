import DoubleSix.RayRoll
import DoubleSix.OwnedUpdate

/-! A one-sided perturbed price controls the effect of a difference
in either direction on *all* checker turns. We use the actual moves
and both permanent player orientations. -/
namespace DoubleSix.Drift
open DoubleSix.Segment DoubleSix.Arena DoubleSix.Full DoubleSix.Unlimited DoubleSix.Rules
open DoubleSix.Owned (Tray preserve)
open DoubleSix.Ray (outcome)
open DoubleSix.Bear (rolls sum_mono)
open DoubleSix.Executable (terms)
noncomputable section

def activeRow (k : ℕ) (s : Node) : Prop := Tray k s.1.val ∧ s.2.2 ≠ none
def see (p : Bool) (v : ℝ) : ℝ := if p then -v else v
def price (x : Node → ℝ) (s : Node) := see s.2.1 (x s)
def die (j : Bool) (x : Node → ℝ) (s : Node) (r : Roll) :=
  fold (pay _ x) (choices (terms (unitRoll j)) s s.2.2 r)
def Near (k : ℕ) (h x y : Node → ℝ) (d : ℝ) :=
  ∀ s, activeRow k s → |x s - y s| ≤ h s*d
def Probe (k : ℕ) (h x z : Node → ℝ) (K : ℝ) :=
  ∀ s, activeRow k s → h s ≤ K*(price x s - price z s)

variable {k : ℕ} {j : Bool} {s : Node} {r : Roll} {x y z h : Node → ℝ} {t K d : ℝ}

theorem alt (j : Bool) (m : Plays s r) (x : Node → ℝ) :
    see s.2.1 (outcome j s r m x) ≤ see s.2.1 (die j x s r) := by
  have a := (all_actions (terms (unitRoll j)) s s.2.2 r (pay _ x)).2 m
  unfold see outcome die
  split
  next b => exact neg_le_neg (by simpa only [b,if_true] using a)
  next b => simpa only [if_neg b] using a

theorem compareChild {p : Bool} {a b c u : ℝ}
    (dist : |a-b| ≤ u*d) (probe : u ≤ K*(see (!p) a - see (!p) c))
    (hd : 0 ≤ d) :
    see p b ≤ mix (d*K) (see p a) (see p c) := by
  have g := mul_le_mul_of_nonneg_right probe hd
  obtain ⟨f,e⟩ := abs_le.mp dist
  cases p <;> simp only [see,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,
    mix] at * <;> linarith only [f,e,g]

theorem compareMove (j : Bool) (u : activeRow k s)
    (dist : Near k h x y d) (probe : Probe k h x z K) (hd : 0 ≤ d)
    (m : Plays s r) :
    see s.2.1 (outcome j s r m y) ≤ mix (d*K) (see s.2.1 (outcome j s r m x))
      (see s.2.1 (outcome j s r m z)) := by
  have ok := preserve u.1 (tr:=m.val.1) (z:=m.val.2) m.property
  by_cases e : finished m.val.2.swap
  · simp only [outcome,next,e,dif_pos,pay,Sum.elim_inl,id,mix]
    exact le_of_eq (by ring)
  · simp only [outcome,next,dif_neg e,pay,Sum.elim_inr]
    let v : Node := (⟨m.val.2.swap, valid_swap (turn_valid s.1.property.1 m.property),
      turn_unlocked m.property s.1.property.2.1,e⟩,!s.2.1,s.2.2)
    have a : activeRow k v := ⟨⟨ok.2,ok.1⟩,u.2⟩
    exact compareChild (p:=s.2.1) (c:=z v) (dist v a) (probe v a) hd

theorem compareDie (j : Bool) (u : activeRow k s)
    (dist : Near k h x y d) (probe : Probe k h x z K) (hd : 0 ≤ d)
    (t0 : 0 ≤ d*K) (t1 : d*K ≤ 1) (r : Roll) :
    see s.2.1 (die j y s r) ≤ mix (d*K) (see s.2.1 (die j x s r))
      (see s.2.1 (die j z s r)) := by
  obtain ⟨m,hm⟩ := (all_actions (terms (unitRoll j)) s s.2.2 r (pay _ y)).1
  change die j y s r = outcome j s r m y at hm
  rw [hm]
  exact (compareMove j u dist probe hd m).trans (mix_mono t0 t1 (alt j m x) (alt j m z))

theorem compareRoll (j : Bool) (u : activeRow k s)
    (dist : Near k h x y d) (probe : Probe k h x z K) (hd : 0 ≤ d)
    (t0 : 0 ≤ d*K) (t1 : d*K ≤ 1) :
    price (R j y) s ≤ mix (d*K) (price (R j x) s) (price (R j z) s) := by
  let g (w : Node → ℝ) (r : Roll) := see s.2.1 (die j w s r)
  have sign (w : Node → ℝ) (l : List Roll) :
      see s.2.1 ((l.map (die j w s)).sum / 36) = (l.map (g w)).sum / 36 := by
    induction l with
    | nil => simp [see]
    | cons r l ih =>
      simp only [List.map_cons,List.sum_cons,add_div]
      rw [← ih]
      unfold g see
      split <;> ring
  have mixSum (l : List Roll) :
      mix (d*K) ((l.map (g x)).sum / 36) ((l.map (g z)).sum / 36) =
        (l.map (fun r => mix (d*K) (g x r) (g z r))).sum / 36 := by
    induction l with
    | nil => simp [mix]
    | cons r l ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [add_div (mix _ _ _),← ih]
      unfold mix
      ring
  have form (w : Node → ℝ) : price (R j w) s = (rolls.map (g w)).sum / 36 := sign w _
  rw [form,form,form,mixSum]
  exact div_le_div_of_nonneg_right
    (sum_mono _ _ _ fun r _ => compareDie j u dist probe hd t0 t1 r) (by norm_num)

#print axioms compareRoll
end
end DoubleSix.Drift
