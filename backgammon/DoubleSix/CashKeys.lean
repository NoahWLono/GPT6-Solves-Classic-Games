import DoubleSix.CashSorted

/-! Policy elimination with one price coordinate per canonical state.
The resulting controller is interpreted in the original game. -/
namespace DoubleSix.Cash.Sorted
open DoubleSix.Unlimited
open DoubleSix.Enumerate (Fifteen)
open Code Pivot
variable (j : Bool) (size : Fifteen) (i : Bool)

def domain (size : Fifteen) : List Key :=
  (Canonical.positions size).flatMap fun b =>
    [(b,false,none),(b,true,none),(b,false,some false),(b,true,some false),
     (b,false,some true),(b,true,some true)].map encode

theorem covers (s : Key) : s ∈ domain size := by
  have h : s.val.1 ∈ Canonical.positions size := by
    have e : Canonical.position s.val.1 = s.val.1 := congrArg Prod.fst s.property
    exact e ▸ Canonical.covers size s.val.1
  refine List.mem_flatMap.mpr ⟨s.val.1,h,List.mem_map.mpr ⟨s.val,?_,restore s⟩⟩
  rcases s with ⟨⟨b,t,_|c⟩,h⟩
  · cases t <;> simp
  cases t <;> cases c <;> simp

def program : Program Key := ⟨domain size,turn j,i⟩

theorem model : (program j size i).Target (game j) (Whole.ref j i ∘ decode) := by
  have h := Whole.applies j size i
  have low : initial ≤ Whole.ref j i := fun s => (h.edge s).le
  exact ⟨covers size,fun _ => rfl,(link j).rules h.legal,
    (link j).least_rep h.legal h.least low,fun s => h.inside (decode s)⟩

def compute := (program j size i).run (model j size i).terminates
def value := (compute j size i).amount ∘ encode
def quote (t : Raw Node) := evalQ i (value j size i) t
def choose (c : Mode) (t : Raw Node) := (compute j size i).pick c (Shape.convert encode t)
def update (c : Mode) (t : Raw Node) (b : Bool) :=
  (compute j size i).watch c (Shape.convert encode t) b

theorem real_value : liftQ (value j size i) = Whole.ref j i := by
  have h := Whole.applies j size i
  have eq := (compute j size i).solves (model j size i)
  funext s
  exact (congrFun eq (encode s)).trans
    ((link j).fiber h.legal h.least (fun z => (h.edge z).le) s)

theorem prices (t : Raw Node) : quote j size i t = Whole.quote j size i t := by
  suffices (quote j size i t : ℝ) = (Whole.quote j size i t : ℝ) by exact_mod_cast this
  rw [quote,Whole.quote,eval_cast,eval_cast,real_value,Whole.real_value]

noncomputable def small :=
  ((compute j size i).verified (model j size i)).scheme (compute j size i).certificate

noncomputable def proof := (link j).expand (small j size i)
noncomputable def bot := (proof j size i).actor

theorem actions (c : Mode) (t : Raw Node) (b : Bool) :
    pureBit (choose j size i c t) = (bot j size i).pick c (real t) ∧
    update j size i c t b = (bot j size i).update c (real t) b := by
  have e := (compute j size i).policy_ok (model j size i) c (Shape.convert encode t) b
  rw [Shape.compile] at e
  exact ⟨e.1.trans ((link j).acts (small j size i) c (real t)),
    e.2.trans ((link j).sees (small j size i) c (real t) b)⟩

theorem optimal (t : Raw Node) (h : Board.Phase j (real t)) :
    Entry.Security (Board.table j) i (bot j size i) (real t) none (quote j size i t) ∧
    IsGreatest (Entry.guarantees (Board.table j) i (real t)) (quote j size i t : ℝ) := by
  rw [quote,eval_cast]
  have box (s : Node) : |liftQ (value j size i) s| ≤ 3 := by
    rw [real_value]
    exact (Whole.applies j size i).inside _
  exact Entry.optimal (proof j size i) (Board.certificate j) box _ (Board.ready _ h)

def agree (t : Raw Node) := decide (quote j size false t = -quote j size true t)

theorem eq_iff (t : Raw Node) (h : Board.Phase j (real t)) :
    agree j size t = true ↔ Entry.saddle (Board.table j) (real t) := by
  rw [agree,prices,prices]
  exact Whole.eq_iff _ _ _ h

#print axioms real_value
#print axioms actions
#print axioms optimal
#print axioms eq_iff
end DoubleSix.Cash.Sorted
