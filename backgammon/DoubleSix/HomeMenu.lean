import DoubleSix.Thin
import DoubleSix.RaceEval
import DoubleSix.Post

/-! A finite certificate for the checker part of a separated endgame.
Each side has an arbitrary local index. Zero denotes a finished mover.
Only the turns touched by the certificate need be tabulated. -/
namespace DoubleSix.Endgame
open DoubleSix.Rules DoubleSix.Rules.Race DoubleSix.Full DoubleSix.Arena
open DoubleSix.Bear (rolls)

structure Chart where
  side : Nat → Side
  menu : Nat → Roll → List Nat

def Repr (g : Chart) (a : Side) (i : Nat) :=
  Same a (g.side i) ∧ (i=0 ↔ ¬active a)
instance (g a i) : Decidable (Repr g a i) := by unfold Repr; infer_instance

def Covers (g : Chart) (i : Nat) (r : Roll) :=
  let l := ends (g.side i) r.1 r.2
  (∀ z ∈ l, ∃ k ∈ g.menu i r, Repr g z k) ∧ (∀ k ∈ g.menu i r, ∃ z ∈ l, Repr g z k)

instance (g i r) : Decidable (Covers g i r) := by unfold Covers; dsimp; infer_instance

structure At (g : Chart) (b : Position) (i j : Nat) : Prop where
  sep : apart b.val
  off : Late.Off b.val
  mine : Repr g b.val.1 i
  theirs : Repr g b.val.2 j

variable {g : Chart} {a a' : Side} {i j k : Nat} {b : Position} {r : Roll}
  {C : Type} {s : State C} {m : Plays s r}

theorem Repr.of_same (e : Same a a') (p : Repr g a' i) : Repr g a i :=
  ⟨e.trans p.1,p.2.trans (not_congr e.live.symm)⟩

theorem other_live (b : Position) : active b.val.2 :=
  Classical.byContradiction fun h => b.property.2.2 (.inr h)

theorem sides_after (v : At g s.1 i j) (dr : r ∈ rolls) (m : Plays s r) :
    m.val.2.2 = s.1.val.2 ∧ m.val.2.1 ∈ ends s.1.val.1 r.1 r.2 :=
  (endpoints s.1.property.1 v.sep (other_live s.1) (pips r dr).1 (pips r dr).2).mp
    ⟨m.val.1,m.property⟩

theorem forward (v : At g s.1 i j) (dr : r ∈ rolls) (u : Covers g i r) (m : Plays s r) :
    ∃ k ∈ g.menu i r, Repr g m.val.2.1 k := by
  obtain ⟨y,hy,h⟩ := v.mine.1.turn (sides_after v dr m).2
  obtain ⟨k,hk,t⟩ := u.1 y hy
  exact ⟨k,hk,Repr.of_same h t⟩

theorem backward (v : At g s.1 i j) (dr : r ∈ rolls) (u : Covers g i r)
    (hk : k ∈ g.menu i r) : ∃ m : Plays s r, Repr g m.val.2.1 k := by
  obtain ⟨z,hz,p⟩ := u.2 k hk
  obtain ⟨a,ha,h⟩ := v.mine.1.symm.turn hz
  obtain ⟨tr,t⟩ := (endpoints (z:=(a,s.1.val.2)) s.1.property.1 v.sep (other_live s.1)
    (pips r dr).1 (pips r dr).2).mpr ⟨rfl,ha⟩
  exact ⟨⟨_,t⟩,Repr.of_same h.symm p⟩

theorem done (p : Repr g m.val.2.1 k) : finished m.val.2.swap ↔ k=0 := by
  constructor
  · intro e
    exact p.2.mpr (played_out s r m e)
  exact fun e => .inr (p.2.mp e)

def child (m : Plays s r) (live : ¬finished m.val.2.swap) : Position :=
  ⟨m.val.2.swap,valid_swap (turn_valid s.1.property.1 m.property),
    turn_unlocked m.property s.1.property.2.1,live⟩

theorem shift (v : At g s.1 i j) (dr : r ∈ rolls)
    (p : Repr g m.val.2.1 k) (live : ¬finished m.val.2.swap) :
    At g (child m live) j k ∧ horizon (child m live).val < horizon s.1.val := by
  have w := Late.off_turn v.off (tr:=m.val.1) (z:=m.val.2) m.property
  have a : active s.1.val.1 := Classical.byContradiction fun h => s.1.property.2.2 (.inl h)
  have l := Race.decreases s.1.property.1 v.sep a (other_live s.1) (pips r dr).1 (pips r dr).2 m.property
  have t : Repr g m.val.2.2 j := (sides_after v dr m).1.symm ▸ v.theirs
  exact ⟨⟨l.2,⟨w.2,w.1⟩,t,p⟩,l.1⟩

#print axioms forward
#print axioms backward
#print axioms shift
end DoubleSix.Endgame
