import DoubleSix.LoneValues

/-! Link the checked comparisons to unrestricted continuation play
in the full 15-checker arena. The off checkers serve as padding for
variants in which a lone active checker is the original force. -/
namespace DoubleSix.Lone
noncomputable section
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena
open DoubleSix.Last (board pad)
open DoubleSix.Bear (rolls)

def sign (p : Bool) : ℝ := if p then -1 else 1
def WinLaw (r : Terms Unit) (a b : ℝ) :=
  (∀ p, r.canOffer p () = false) ∧
  ∀ p y, 0<y → y≤25 → r.win p () (pad 14 y) = sign p * purse a b y

def inside (s : State Unit) := ∃ x y, live x y ∧ s.1.val = board 14 (x,y)
def vector (a b : ℝ) (s : State Unit) :=
  sign s.2.1 * equity a b (s.1.val.1.headD 0) (s.1.val.2.headD 0)
def Agrees (a b : ℝ) (v : State Unit → ℝ) :=
  ∀ s, inside s → v s = vector a b s

variable {x y : Nat} {a b : ℝ} {s : State Unit} {v : State Unit → ℝ}
  {r : Terms Unit} {d : Roll}

theorem active_pad (y : Nat) : active (pad 14 y) ↔ 0<y := by
  simp [active,pad,List.mem_replicate]

theorem valid_pad {x y : Nat} (ok : live x y) :
    Valid 15 (board 14 (x,y)) ∧ unlocked (board 14 (x,y)) ∧ ¬finished (board 14 (x,y)) := by
  refine ⟨?_,?_,?_⟩
  · simp [Valid,board,pad,List.mem_replicate]
    unfold live at ok
    omega
  · intro hx _
    have eq : x = 25 := by simp [board,pad,List.mem_replicate] at hx; omega
    subst x
    exact .inl ⟨1,(step 14 y (by decide : 0<25) (by decide) (by decide) (by decide)).1⟩
  simp only [finished,board,active_pad,ok.1,ok.2.2.1,not_true_eq_false,or_self,not_false_eq_true]

def atBoard {x y : Nat} (ok : live x y) : Position := ⟨_,valid_pad ok⟩

theorem continuation {u : Route} (t : Plays s d) (who : t.val = pack 14 u) :
    (0 < u.y ∧ u.y ≤ 25) ∧
    (finished t.val.2.swap ↔ u.x=0) ∧
    (¬finished t.val.2.swap → live u.y u.x) := by
  obtain ⟨_,_,p⟩ := ((moves_iff _ _ _ _).mp t.property).1
  have act := opponent_still p (Classical.byContradiction
    (fun h => s.1.property.2.2 (.inr h)))
  have val := turn_valid s.1.property.1 t.property
  rw [who] at val act ⊢
  have pos := (active_pad u.y).mp act
  have fin : finished (pack 14 u).2.swap ↔ u.x=0 := by
    simp [pack,board,finished,Prod.swap,active_pad,pos]
  have le_y := val.2.2.2.1 u.y List.mem_cons_self
  have le_x := val.2.2.1 u.x List.mem_cons_self
  refine ⟨⟨pos,le_y⟩,fin,?_⟩
  intro f
  have nz := mt fin.mpr f
  refine ⟨pos,le_y,by omega,le_x,?_⟩
  intro clash
  have bad := val.2.2.2.2 u.x List.mem_cons_self (by omega) (by omega)
  rw [show 25-u.x=u.y by omega] at bad
  exact bad List.mem_cons_self

theorem price (law : WinLaw r a b) (agree : Agrees a b v)
    {u : Route} (t : Plays s d) (who : t.val = pack 14 u) :
    pay _ v (next r s () d t) = sign s.2.1 * reward a b u := by
  obtain ⟨⟨yp,hy⟩,fin,ok⟩ := continuation t who
  rw [reward_eq]
  by_cases f : finished t.val.2.swap
  · simp only [next,dif_pos f,pay,Sum.elim_inl,id,if_pos (fin.mp f)]
    rw [who]
    exact law.2 _ _ yp hy
  simp only [next,dif_neg f,pay,Sum.elim_inr,if_neg (mt fin.mpr f)]
  rw [agree _ ⟨u.y,u.x,ok f,by simp only [who,pack,board,Prod.swap]⟩]
  simp only [vector,who,pack,board,pad,List.headD_cons,sign]
  cases s.2.1 <;> simp

def chosen (whereAt : s.1.val=board 14 (x,y)) (ok : live x y) (faces : d ∈ rolls) :
    Plays s d :=
  ⟨pack 14 (choice x y d), by
    rw [whereAt]
    exact legal 14 ok (facesOf d faces).1 (facesOf d faces).2⟩

theorem branch (law : WinLaw r a b) (cone : Cone a b) (agree : Agrees a b v)
    (whereAt : s.1.val=board 14 (x,y)) (ok : live x y) (faces : d ∈ rolls) :
    fold (pay _ v) (choices r s () d) = sign s.2.1 * reward a b (choice x y d) := by
  obtain ⟨⟨t,he⟩,opt⟩ := all_actions r s () d (pay _ v)
  have m : t.val ∈ moves (board 14 (x,y)) d.1 d.2 := by
    rw [← whereAt]
    exact t.property
  obtain ⟨u,who,pref⟩ := rivals ok (facesOf d faces).1 (facesOf d faces).2 m
  have h := opt (chosen whereAt ok faces)
  rw [price law agree _ (show (chosen whereAt ok faces).val = pack 14 (choice x y d) from rfl)] at h
  rw [price law agree _ who] at he
  rw [he] at h ⊢
  have upper := secure cone pref
  cases is : s.2.1 <;> simp only [is,sign,Bool.false_eq_true,if_true,if_false,neg_one_mul,
    one_mul,neg_le_neg_iff,neg_inj] at h ⊢ <;> exact le_antisymm upper h

#print axioms continuation
#print axioms branch
end
end DoubleSix.Lone
