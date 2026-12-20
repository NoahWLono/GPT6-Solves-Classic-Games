import DoubleSix.LonePrices
import DoubleSix.Advice

/-! Arbitrarily relabeled checkers. No change of the die/source
trace is needed. The zero padding may occur anywhere on the lists. -/
namespace DoubleSix.Lone
noncomputable section
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules
open DoubleSix.Bear (rolls)
open DoubleSix.Last (board pad)

variable {x y : Nat} {a b : ℝ} {s : State Unit} {r : Terms Unit} {d : Roll}

def One (s : State Unit) :=
  live s.1.val.1.sum s.1.val.2.sum ∧ Perm (board 14 (s.1.val.1.sum,s.1.val.2.sum)) s.1.val

theorem distances (eq : Perm (board 14 (x,y)) s.1.val) :
    s.1.val.1.sum = x ∧ s.1.val.2.sum = y := by
  rw [← eq.1.sum_eq,← eq.2.sum_eq]
  simp [board,pad]

theorem represented (ok : live x y) (eq : Perm (board 14 (x,y)) s.1.val) : One s := by
  unfold One
  rw [(distances eq).1,(distances eq).2]
  exact ⟨ok,eq⟩

def Follows (t : Plays s d) :=
  let u := choice s.1.val.1.sum s.1.val.2.sum d
  t.val.1 = u.path ∧ Perm (board 14 (u.x,u.y)) t.val.2

theorem available (one : One s) (f : d ∈ rolls) : ∃ t : Plays s d, Follows t := by
  let u := choice s.1.val.1.sum s.1.val.2.sum d
  have h : (u.path,board 14 (u.x,u.y)) ∈ moves (board 14 (s.1.val.1.sum,s.1.val.2.sum)) d.1 d.2 :=
    legal _ one.1 (facesOf _ f).1 (facesOf _ f).2
  obtain ⟨b,m,perm⟩ := change_turn one.2 h
  exact ⟨⟨_,m⟩,rfl,perm⟩

open Classical in
def explicitMove (s : State Unit) (d : Roll) : Plays s d :=
  if h : One s ∧ d ∈ rolls then (available h.1 h.2).choose else base s d

theorem implements (one : One s) (f : d ∈ rolls) : Follows (explicitMove s d) := by
  rw [explicitMove,dif_pos (And.intro one f)]
  exact (available one f).choose_spec

theorem evaluate (law : WinLaw r a b) (vis : Symmetry.Invisible r) (cone : Cone a b)
    (ok : live x y) (eq : Perm (board 14 (x,y)) s.1.val) :
    value _ (game r) s = sign s.2.1 * equity a b x y := by
  let t : State Unit := (atBoard ok,s.2.1,())
  have same : value _ (game r) t = value _ (game r) s :=
    Symmetry.value_eq vis (atBoard ok) s.1 eq s.2.1 ()
  rw [← same,true_values law cone t ⟨x,y,ok,rfl⟩]
  rfl

theorem play_value (vis : Symmetry.Invisible r) (win : Optimal r)
    (one : One s) (f : d ∈ rolls) (t : Plays s d) (act : Follows t) :
    fold (pay _ (value _ (game r))) (choices r s s.2.2 d) =
      pay _ (value _ (game r)) (next r s s.2.2 d t) := by
  let s' : State Unit := (atBoard one.1,s.2.1,())
  have w : s'.1.val = board 14 (s.1.val.1.sum,s.1.val.2.sum) := rfl
  let u := chosen w one.1 f
  have p : Perm u.val.2 t.val.2 := act.2
  have best : fold (pay _ (value _ (game r))) (choices r s' () d) =
      fold (pay _ (value _ (game r))) (choices r s s.2.2 d) :=
    Symmetry.best vis (Symmetry.value_eq vis) (a:=atBoard one.1) (b:=s.1) one.2 s.2.1 () d
  rw [← best,win w one.1 f]
  by_cases e : finished u.val.2.swap
  · have g := p.swap.live.mp e
    simp only [u] at e
    simp only [next,dif_pos e,dif_pos g,pay,Sum.elim_inl,id]
    exact vis _ _ _ _ p.2
  have g := mt p.swap.live.mpr e
  simp only [u] at e
  simp only [next,dif_neg e,dif_neg g,pay,Sum.elim_inr]
  exact Symmetry.value_eq vis _ _ p.swap _ _

def program (vis : Symmetry.Invisible r) (no : ∀ j, r.canOffer j () = false) (win : Optimal r) :
    Realize.Advice r where
  applies := One
  checker := explicitMove
  no_offer s _ := no s.2.1
  best _ one _ f := play_value vis win one f _ (implements one f)

def advice (vis : Symmetry.Invisible r) (law : WinLaw r a b) (cone : Cone a b) :
    Realize.Advice r := program vis law.1 (optimal law cone)

#print axioms implements
#print axioms evaluate
#print axioms play_value
end
end DoubleSix.Lone
