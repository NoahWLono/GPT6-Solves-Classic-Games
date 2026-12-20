import DoubleSix.Separated
import DoubleSix.Factor
import DoubleSix.Bear

/-! A feedback cut for the full checker game. Every live dependency
is either stored, or strictly earlier in total pip order. -/
namespace DoubleSix.Fold
open DoubleSix.Rules
open DoubleSix.Bear (rolls dice)

variable {b z : Board} {tr : Path} {ds : List Nat} {d e : Nat} {u : Result}

def stuck (b : Board) (d : Nat) := ∀ p ∈ List.range 26, ¬ Allows b d p
instance (b d) : Decidable (stuck b d) := by unfold stuck; infer_instance

def seed (b : Board) :=
  25 ∈ b.1 ∨ (25 ∉ b.2 ∧ ∃ d ∈ dice, stuck b.swap d)

instance (b : Board) : Decidable (seed b) := by unfold seed; infer_instance

def load (b : Board) := finished b ∨ seed b
instance (b : Board) : Decidable (load b) := by
  unfold load finished active
  infer_instance

def size (b : Board) := b.1.sum + b.2.sum

theorem pass_first (a : Turn b d e u) (p : u.1 = []) : stuck b d := by
  intro i _ h
  have v : candidate b d e ([(d,i)],applyStep b d i) := by
    unfold candidate orders
    split
    · exact ⟨[d,d,d,d],List.mem_cons_self,Prefix.more h (.nil _ _)⟩
    exact ⟨[d,e],List.mem_cons_self,Prefix.more h (.nil _ _)⟩
  have g := (a.2 _ v).1
  rw [p] at g
  simp at g

theorem forced (h : stuck b d) : ([],b) ∈ moves b d d := by
  rw [moves_iff]
  have only : orders d d = [[d,d,d,d]] := by simp [orders]
  refine ⟨⟨_,by rw [only]; exact List.mem_cons_self,Prefix.nil _ _⟩,?_⟩
  rintro ⟨path,w⟩ ⟨l,o,f⟩
  rw [only,List.mem_singleton] at o
  subst l
  change Prefix b [d,d,d,d] path w at f
  cases f with
  | nil => simp [noWorse]
  | more a _ =>
    exact (h _ (List.mem_range.mpr (Nat.lt_succ_of_le a.2.2.2.2.1)) a).elim

theorem walk (f : Prefix b ds tr z) (free : 25 ∉ z.2) :
    z.2 = b.2 ∧ (tr = [] ∧ z = b ∨ z.1.sum < b.1.sum) := by
  induction f with
  | nil => exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  | @more b d p ds tr z a _ ih =>
    obtain ⟨eq,q⟩ := ih free
    have clean : ¬blot b d p := by
      intro hit
      apply free
      rw [eq]
      simp [applyStep,hit]
    have w := Race.erase_sum id a.2.2.1
    simp at w
    have t : z.1.sum ≤ (applyStep b d p).1.sum := by
      rcases q with ⟨_,rfl⟩|lt
      · exact Nat.le_refl _
      exact Nat.le_of_lt lt
    refine ⟨eq.trans (by simp [applyStep,clean]),.inr ?_⟩
    simp only [applyStep,List.sum_cons] at t
    have hd := a.1
    have hp := a.2.2.2.1
    omega

theorem descent (start : ¬seed b) (a : Turn b d e u) (hd : d ∈ dice) :
    seed u.2.swap ∨ size u.2.swap < size b := by
  by_cases bar : 25 ∈ u.2.2
  · exact .inl (.inl bar)
  obtain ⟨_,_,f⟩ := a.1
  obtain ⟨eq,⟨p,v⟩|dec⟩ := walk f bar
  · rw [v]
    exact .inl (.inr ⟨fun q => start (.inl q),d,hd,pass_first a p⟩)
  right
  simp only [size,Prod.fst_swap,Prod.snd_swap,eq]
  omega

theorem edge (start : ¬load b) (a : u ∈ moves b d e) (hd : d ∈ dice) :
    load u.2.swap ∨ size u.2.swap < size b := by
  rcases descent (fun q => start (.inr q)) ((moves_iff _ _ _ _).mp a) hd with h|h
  · exact .inl (.inr h)
  exact .inr h

#print axioms forced
#print axioms descent
end DoubleSix.Fold
