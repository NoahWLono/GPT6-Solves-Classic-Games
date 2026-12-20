import DoubleSix.Mirror

/-! Condition the one-turn operator on dice which can enter.
The signed child for each of the 25 dances is the other roller with the
same rights, at exactly the same board in roller coordinates. -/
namespace DoubleSix.Dance
open DoubleSix.Unlimited DoubleSix.Rules DoubleSix.Full DoubleSix.Arena
open DoubleSix.Bear (rolls sum_mono)
open DoubleSix.Executable (terms)

/-- The first point which permits entry, with 6 as default. -/
def hole (b : Position) :=
  if b.val.2.count 1 < 2 then 1 else if b.val.2.count 2 < 2 then 2 else
  if b.val.2.count 3 < 2 then 3 else if b.val.2.count 4 < 2 then 4 else
  if b.val.2.count 5 < 2 then 5 else 6

theorem face (b : Position) : hole b ∈ Bear.dice := by
  unfold hole
  split_ifs <;> decide

structure Five (b : Position) : Prop where
  equal : b.val.swap = b.val
  bar : 25 ∈ b.val.1
  made : ∀ i ∈ Bear.dice, i ≠ hole b → 2 ≤ b.val.2.count i

def fired (b : Position) (r : Roll) : Bool := r.1 == hole b || r.2 == hole b
def waitCount (b : Position) (l : List Roll) :=
  (l.map fun r => if fired b r then (0:ℕ) else 1).sum

theorem waits (b : Position) : waitCount b rolls = 25 := by
  have count : ∀ d ∈ Bear.dice,
      (rolls.map fun r => if (r.1 == d || r.2 == d) then (0:ℕ) else 1).sum = 25 := by
    decide +kernel
  exact count _ (face b)

def side : Side := [1,1,2,2,3,3,4,4,5,5,6,7,8,9,25]
def test : Position := ⟨(side,side),by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  exact fun _ _ => Or.inl ⟨6,by decide +kernel⟩⟩

theorem sample : Five test := ⟨rfl,by decide +kernel,by decide +kernel⟩

variable {b : Position}

theorem dance (h : Five b) (r : Roll) (hr : r ∈ rolls) (hl : fired b r = false)
    (a : Result) (ha : a ∈ moves b.val r.1 r.2) : a.2.swap = b.val := by
  obtain ⟨l,ord,pr⟩ := ((moves_iff _ _ _ _).mp ha).1
  have dice : ∀ d ∈ l, d ∈ Bear.dice ∧ d ≠ hole b := by
    obtain ⟨d,hd,u⟩ := List.mem_flatMap.mp hr
    obtain ⟨e,he,eq⟩ := List.mem_map.mp u
    subst r
    simp only [fired,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at hl
    have a : d ∈ Bear.dice ∧ d ≠ hole b := ⟨hd,hl.1⟩
    have t : e ∈ Bear.dice ∧ e ≠ hole b := ⟨he,hl.2⟩
    simp only [orders] at ord
    split at ord <;> simp only [List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] at ord
    · subst l; simpa only [List.mem_cons,List.not_mem_nil,or_false,or_self,forall_eq] using a
    · rcases ord with rfl|rfl <;> intro i hi <;>
        rcases List.mem_cons.mp hi with rfl|hi
      · exact a
      · exact (List.mem_singleton.mp hi).symm ▸ t
      · exact t
      · exact (List.mem_singleton.mp hi).symm ▸ a
  rcases a with ⟨tr,z⟩
  change Prefix b.val l tr z at pr
  cases pr with
  | nil => exact h.equal
  | @more _ d p _ _ _ allow _ =>
    have eq := (reentry allow h.bar).1
    subst p
    have v := allow.2.2.2.2.2.2
    have lt : d < 25 := by have := allow.2.1; omega
    rw [if_pos lt,show (25-(25-d)) = d by omega] at v
    have := h.made d (dice d List.mem_cons_self).1 (dice d List.mem_cons_self).2
    omega

variable (j : Bool)
noncomputable def eval (x : Node → ℝ) (s : Node) (r : Roll) :=
  fold (pay _ x) (choices (terms (unitRoll j)) s s.2.2 r)

noncomputable def exit (x : Node → ℝ) (s : Node) :=
  (rolls.map fun r => if fired s.1 r then eval j x s r else 0).sum / 11

theorem untouched (h : Five b) (p : Bool) (c : Rights) (x : Node → ℝ)
    (r : Roll) (hr : r ∈ rolls) (hl : fired b r = false) :
    eval j x (b,p,c) r = x (b,!p,c) := by
  obtain ⟨m,eq⟩ := (all_actions (terms (unitRoll j)) (b,p,c) c r (pay _ x)).1
  have w := dance h r hr hl m.val m.property
  have act : ¬finished m.val.2.swap := by rw [w]; exact b.property.2.2
  refine eq.trans ?_
  simp only [next,dif_neg act,pay,Sum.elim_inr]
  congr 2
  exact Subtype.ext w

theorem split_roll (h : Five b) (p : Bool) (c : Rights) (x : Node → ℝ) :
    36 * R j x (b,p,c) = 11*exit j x (b,p,c) + 25*x (b,!p,c) := by
  let f := eval j x (b,p,c)
  have splitSum (l : List Roll) (hl : ∀ r ∈ l, r ∈ rolls) :
      (l.map f).sum = (l.map fun r => if fired b r then f r else 0).sum +
        (waitCount b l:ℝ) * x (b,!p,c) := by
    induction l with
    | nil => simp [waitCount]
    | cons r l ih =>
      specialize ih fun t ht => hl t (List.mem_cons_of_mem _ ht)
      cases m : fired b r
      · have eq : f r = x (b,!p,c) := untouched j h p c x r (hl _ List.mem_cons_self) m
        simp only [List.map_cons,List.sum_cons,eq,ih,waitCount,m,Bool.false_eq_true,if_false,
          Nat.cast_add,Nat.cast_one]
        ring
      · simp only [List.map_cons,List.sum_cons,ih,waitCount,m,if_true,Nat.cast_add,Nat.cast_zero]
        ring
  have sum := splitSum rolls (fun _ h => h)
  rw [waits] at sum
  change 36 * ((rolls.map f).sum / 36) =
    11 * ((rolls.map fun r => if fired b r then f r else 0).sum / 11) + _
  rw [sum]
  push_cast
  ring

theorem exit_mono {x y : Node → ℝ} (h : x ≤ y) (s : Node) : exit j x s ≤ exit j y s := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_mono
  intro r _
  split
  · apply monotone_fold
    intro l
    unfold pay
    cases l.target with
    | inl => exact le_rfl
    | inr t => exact h t
  · exact le_rfl

#print axioms split_roll
#print axioms sample
end DoubleSix.Dance
